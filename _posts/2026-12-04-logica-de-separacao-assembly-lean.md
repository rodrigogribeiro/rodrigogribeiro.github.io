---
layout: post
lang: pt-BR
alt_url: /blog/2026/separation-logic-assembly-lean/
permalink: /pt/blog/2026/logica-de-separacao-assembly-lean/
title: "Verificando programas assembly em Lean: lógica de separação e um VCG verificado"
description: "Um passeio guiado por uma pequena formalização em Lean 4: uma linguagem assembly, sua semântica operacional, uma lógica de separação, um cálculo de pré-condições mais fracas e um gerador de condições de verificação provado correto."
date: 2026-12-04
tags: [Lean, lógica de separação, verificação de programas, assembly]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge only knows Lean 3: do not flag valid Lean 4 syntax (get?, {a}, subscripts) as errors. */
  .language-lean .err { color: inherit; background: none; border: 0; }
</style>

Este post é um passeio guiado por um pequeno desenvolvimento em Lean 4 que uso como tutorial: a
formalização de uma **linguagem assembly** de brinquedo, de uma **lógica de separação** para
raciocinar sobre seus programas e de um **gerador de condições de verificação** (VCG, do inglês
_verification condition generator_) provado correto. Todo o desenvolvimento tem menos de 600
linhas de Lean (usando a Mathlib) e não contém nenhum `sorry`.

O objetivo não é construir um verificador realista, mas mostrar, num cenário pequeno o bastante
para caber na cabeça, como as peças clássicas da verificação de programas se encaixam dentro de
um assistente de provas:

1. **Sintaxe** — registradores, instruções e programas;
2. **Semântica operacional** — o que um passo da máquina faz;
3. **Lógica de separação** — asserções sobre registradores e sobre a _posse_ de células de
   memória, e triplas de Hoare definidas como um sistema de provas indutivo;
4. **Pré-condições mais fracas e um VCG** — funções que _calculam_ a pré-condição de um trecho de
   código, junto com teoremas afirmando que o que elas calculam é derivável na lógica.

O código está organizado assim:

| Arquivo               | Conteúdo                                              |
| --------------------- | ----------------------------------------------------- |
| `Asm/Instr.lean`      | registradores, instruções e programas                 |
| `Asm/Semantics.lean`  | heaps, estados da máquina e a relação de passo `Eval` |
| `Asm/SepLogic.lean`   | asserções, conectivos de separação e triplas de Hoare |
| `Asm/VcGen.lean`      | pré-condições mais fracas, o VCG e `wp_sound`         |
| `Asm/VcGenSound.lean` | `blockWP_sound`, `vcg_core_sound` e `vcg_sound`       |
| `Asm/IncrMem.lean`    | um exemplo completo: ler, incrementar e gravar        |

O repositório é [rodrigogribeiro/tutorial-asm-lean](https://github.com/rodrigogribeiro/tutorial-asm-lean).

## 1. Sintaxe

Registradores são identificados por números naturais. Derivamos igualdade decidível porque a
semântica precisa comparar registradores (por exemplo, ao atualizar um registrador e manter os
demais inalterados):

```lean
inductive Reg : Type where
| Name : ℕ → Reg
deriving DecidableEq
```

O conjunto de instruções é propositalmente mínimo, mas contém os três ingredientes que tornam
interessante a verificação de assembly: aritmética sobre registradores, acesso à memória por meio
de endereços guardados em registradores e fluxo de controle não estruturado (um desvio
condicional).

```lean
inductive Instr : Type where
  -- Arithmetic
  | ADD (src dest : Reg) : Instr   -- dest := dest + src
  | MUL (src dest : Reg) : Instr   -- dest := dest * src
  -- Register transfer
  | MOV (src dest : Reg) : Instr   -- dest := src
  | MOVI (dest : Reg)(val : ℕ) : Instr
  -- Memory
  | LOAD  (dst addr : Reg) : Instr -- dst  := mem[reg[addr]]
  | STORE (src addr : Reg) : Instr -- mem[reg[addr]] := reg[src]
  -- Control flow
  | JNZ (cond : Reg) (target : ℕ) : Instr -- if reg[cond] ≠ 0 then pc := target
  deriving DecidableEq

abbrev Code := List Instr
```

Um programa é simplesmente uma lista de instruções, e o **contador de programa** (`pc`) é um
índice nessa lista. A busca da instrução em `pc` é feita por uma pequena função `get?` que
devolve um `Option`: `none` significa que `pc` aponta para depois do fim do programa, o que
interpretaremos como o programa ter _terminado_.

```lean
def List.get? {a} (xs : List a) (n : ℕ) : Option a :=
  match xs, n with
  | [] , _ => .none
  | y :: _, 0  => .some y
  | _ :: ys , m + 1 => ys.get? m
```

Definir `get?` à mão (em vez de usar uma função da biblioteca) tem uma consequência agradável:
equações como `(i :: rest).get? 0 = some i` valem por `rfl`, o que simplifica as provas adiante.

## 2. Estados da máquina e heaps

Um estado da máquina tem dois componentes: um **banco de registradores**, que associa um valor a
cada registrador, e um **heap**. O heap é uma função _parcial_ de endereços em valores:

```lean
abbrev Heap := ℕ → Option ℕ

structure State where
  regs : Reg → ℕ
  mem  : Heap
```

A parcialidade é a decisão de projeto central. Na lógica de separação, `mem a = none` não
significa "o endereço `a` contém lixo"; significa que o programa atual **não possui** o endereço
`a`. Dividir e unir heaps modela, então, a transferência de posse entre partes de um programa.
Três operações sobre heaps sustentam essa visão:

```lean
/-- Two heaps are disjoint when their domains do not overlap. -/
def disjoint (h₁ h₂ : Heap) : Prop :=
  ∀ a, h₁ a = none ∨ h₂ a = none

/-- Left-biased union of two heaps.
    Well-behaved (commutative on values) when
    the heaps are disjoint. -/
def union (h₁ h₂ : Heap) : Heap :=
  fun a => (h₁ a).orElse (fun _ => h₂ a)

/-- Update a single cell of a heap. -/
def update (h : Heap) (a : ℕ) (v : ℕ) : Heap :=
  Function.update h a (some v)
```

Por fim, duas funções atualizam um registrador ou uma célula de memória de um estado:

```lean
def State.updateReg (s : State) (r : Reg) (v : ℕ) : State :=
  match s with
  | State.mk _ m =>
    State.mk (fun r1 => if r = r1 then v else s.regs r1)
             m
def State.updateMem (s : State) (addr : ℕ) (v : ℕ) : State :=
  State.mk s.regs (s.mem.update addr v)
```

## 3. Semântica operacional

O comportamento de cada instrução é dado por uma relação de **passo pequeno**. Informalmente,
escrevendo $$\langle pc, s\rangle \to \langle pc', s'\rangle$$ para "a máquina no contador de
programa $$pc$$ e no estado $$s$$ vai para $$pc'$$ e o estado $$s'$$", as regras são:

- `ADD src dest`, `MUL src dest`, `MOV src dest`: calculam o novo valor de `dest` e vão para
  `pc + 1`;
- `LOAD dst addr`: se a célula no endereço `regs[addr]` pertence ao programa e contém `v`, faz
  `dst := v` e vai para `pc + 1`;
- `STORE src addr`: escreve `regs[src]` no endereço `regs[addr]` e vai para `pc + 1`;
- `JNZ cond target`: se `regs[cond] ≠ 0`, desvia para `target`; caso contrário, vai para
  `pc + 1`.

Note que `LOAD` **fica preso** quando o endereço não pertence ao programa (`mem a = none`): não há
regra para esse caso. Em Lean, a relação é o predicado indutivo `Eval`. Eis três de seus sete
construtores:

```lean
inductive Eval (code : Code) : ℕ → State → State → Prop where
  /-- ADD: dest := dest + src -/
  | add : ∀ {pc : ℕ}
            {s : State}
            {src dest : Reg}
            {v : ℕ},
            code.get? pc = .some (.ADD src dest) →
            v = (lookupReg s src) + (lookupReg s dest) →
            Eval code (pc + 1) s (updateReg s dest v)
  /-- LOAD: dst := mem[regs[addr]] -/
  | load : ∀ {pc : ℕ}
             {s : State}
             {dst addr : Reg}
             {v val},
             code.get? pc = some (.LOAD dst addr) →
             v = lookupReg s addr →
             .some val = s.mem v →
             Eval code (pc + 1) s (updateReg s dst val)
  /-- JNZ (taken): if regs[cond] ≠ 0, jump to target. -/
  | jnz_taken : ∀ {pc : ℕ}
                  {s : State}
                  {cond : Reg}
                  {target : ℕ},
                  code.get? pc = some (.JNZ cond target) →
                  s.regs cond ≠ 0 →
                  Eval code target s s
  -- ... mul, mov, store e jnz_not_taken são análogos
```

O índice natural de `Eval code pc' s s'` é o contador de programa **depois** do passo: cada regra
busca a instrução em algum `pc` e conclui com o sucessor (`pc + 1` ou `target`). Voltaremos à
semântica operacional no fim do post, ao discutir o que o desenvolvimento prova e o que fica como
trabalho futuro.

## 4. Lógica de separação

### 4.1 Asserções

Uma **asserção** é simplesmente um predicado sobre estados da máquina — uma _imersão rasa_
(_shallow embedding_): reaproveitamos a própria lógica de Lean (`∧`, `∃`, `→`, …) em vez de
definir uma sintaxe de fórmulas.

```lean
abbrev Assert := State → Prop
```

Sobre isso definimos os conectivos usuais da lógica de separação:

```lean
def emp : Assert :=
  fun s => ∀ a, s.mem a = none

def pointsTo (a v : ℕ) : Assert :=
  fun s => s.mem a = some v ∧ ∀ b, b ≠ a → s.mem b = none

def sep (P Q : Assert) : Assert :=
  fun s => ∃ h₁ h₂,
    h₁.disjoint h₂ ∧
    s.mem = h₁.union h₂ ∧
    P (State.mk s.regs h₁) ∧
    Q (State.mk s.regs h₂)

def wand (P Q : Assert) : Assert :=
  fun s => ∀ h', s.mem.disjoint h' →
    P (State.mk s.regs h') →
    Q (State.mk s.regs (s.mem.union h'))
```

- `emp` vale quando o programa não possui **nenhuma** memória;
- `a ↦ v` (_points-to_) vale quando o programa possui **exatamente uma** célula, no endereço
  `a`, contendo `v`;
- `P ∗ Q` (conjunção separada) vale quando o heap pode ser dividido em duas partes
  **disjuntas**, uma satisfazendo `P` e a outra satisfazendo `Q`. Os registradores são
  compartilhados pelos dois lados: apenas a memória está sujeita à noção de posse;
- `P -∗ Q` (_magic wand_, ou implicação separada) vale quando, qualquer que seja o heap disjunto
  satisfazendo `P` que acrescentemos ao atual, o resultado satisfaz `Q`.

A conjunção separada é o que torna possível o raciocínio local. Por exemplo, a asserção
`(a ↦ 1) ∗ (b ↦ 2)` implica `a ≠ b`, porque as duas células precisam estar em heaps disjuntos —
um fato sobre _aliasing_ que, na lógica de Hoare tradicional, teria de ser enunciado e mantido à
mão.

O desenvolvimento também define a consequência lógica (_entailment_), uma conjunção e, o mais
importante para o que vem a seguir, uma **substituição de registrador** `P[r ↦ᵣ v]`, que avalia
`P` no estado em que `r` foi atualizado para `v`:

```lean
def entails (P Q : Assert) : Prop :=
  ∀ s, P s → Q s

def updateReg (P : Assert) (r : Reg) (v : ℕ) : Assert :=
  fun s => P (State.updateReg s r v)

notation:50 a " ↦ "  v => Assert.pointsTo a v
notation:35 P " ∗ "  Q => Assert.sep P Q
notation:25 P " -∗ " Q => Assert.wand P Q
notation:50 P " ⊢ₐ " Q => Assert.entails P Q
notation:50 P "[" r "↦ᵣ" v "]" => Assert.updateReg P r v
```

### 4.2 Triplas de Hoare como um sistema de provas indutivo

A definição central é a tripla de Hoare `⦃ P ⦄ code @ pc ⦃ Q ⦄`. Ela é definida como uma
**proposição indutiva**, com um construtor por regra de inferência. Uma prova de uma tripla é,
portanto, uma árvore de derivação finita que o núcleo de Lean verifica — o mesmo estilo usado para
a lógica de Hoare em _Concrete Semantics_ (Nipkow & Klein) e no projeto VST (Appel et al.).

As regras se dividem em dois grupos. As **regras estruturais** não dependem da instrução
executada:

$$
\frac{P' \vdash P \quad \{P\}\ c\ @\ pc\ \{Q\} \quad Q \vdash Q'}{\{P'\}\ c\ @\ pc\ \{Q'\}}\ (\text{Consequência})
\qquad
\frac{\{P\}\ c\ @\ pc\ \{Q\}}{\{P * R\}\ c\ @\ pc\ \{Q * R\}}\ (\text{Frame})
$$

$$
\frac{\{P\}\ c\ @\ pc\ \{R\} \quad \{R\}\ c\ @\ pc'\ \{Q\}}{\{P\}\ c\ @\ pc\ \{Q\}}\ (\text{Seq})
\qquad
\frac{\{P_1\}\ c\ @\ pc\ \{Q\} \quad \{P_2\}\ c\ @\ pc\ \{Q\}}{\{P_1 \lor P_2\}\ c\ @\ pc\ \{Q\}}\ (\text{Disj})
\qquad
\frac{c[pc] = \bot}{\{Q\}\ c\ @\ pc\ \{Q\}}\ (\text{Halt})
$$

A **regra de frame** é a marca registrada da lógica de separação: uma tripla provada para a parte
do heap que uma instrução usa continua válida quando acrescentamos qualquer pedaço disjunto `R` do
heap, que a instrução não toca. **Halt** diz que, quando não há instrução em `pc`, a máquina não
se move; logo, o que vale agora continua valendo.

As **regras das instruções** são escritas no estilo _para trás_ (_backward_): a pós-condição `Q`
é arbitrária e a pré-condição é exatamente o que precisa valer _antes_ da instrução para que `Q`
valha _depois_ dela. Para instruções sobre registradores, isso é uma substituição:

$$
\frac{c[pc] = \texttt{ADD}\ r_s\ r_d}{\{Q[r_d \leftarrow r_d + r_s]\}\ c\ @\ pc\ \{Q\}}
\qquad
\frac{c[pc] = \texttt{MOVI}\ r_d\ n}{\{Q[r_d \leftarrow n]\}\ c\ @\ pc\ \{Q\}}
$$

Para instruções de memória, a pré-condição também exige a **posse** da célula acessada. É o
existencial `∃ v, mem[regs[addr]] = some v`, que impede ler ou escrever um endereço que não
pertence ao programa:

```lean
| load {prog : List Instr}
       {pc : ℕ}
       {P : Assert}
       {dst addr : Reg}
       (hfetch : prog.get? pc = some (Instr.LOAD dst addr)) :
         Triple (fun s => ∃ val, s.mem (s.regs addr) = some val ∧
                          P (State.updateReg s dst val)) prog pc P
| store {prog : List Instr}
        {pc : ℕ}
        {P : Assert}
        {src addr : Reg}
    (hfetch : prog.get? pc = some (Instr.STORE src addr)) :
      Triple (fun s => ∃ old, s.mem (s.regs addr) = some old ∧
                        P (State.updateMem s (s.regs addr) (s.regs src))) prog pc P
```

O desvio condicional não altera o estado; suas duas regras apenas registram para que lado o
desvio vai:

```lean
| jnz_taken {prog : List Instr} {pc : ℕ} {P : Assert} {cond : Reg} {target : ℕ}
    (hfetch : prog.get? pc = some (Instr.JNZ cond target)) :
      Triple (fun s => s.regs cond ≠ 0 ∧ P s) prog pc P
| jnz_not_taken {prog : List Instr} {pc : ℕ} {P : Assert} {cond : Reg} {target : ℕ}
    (hfetch : prog.get? pc = some (Instr.JNZ cond target)) :
      Triple (fun s => s.regs cond = 0 ∧ P s) prog pc P
```

### 4.3 Uma observação sobre a notação

A tripla é escrita com a notação

```lean
notation:25 "⦃" P "⦄" prog:arg "@" pc:arg "⦃" Q "⦄" => Triple P prog pc Q
```

As anotações `:arg` não são enfeite: elas restringem `prog` e `pc` à precedência de _argumento_,
de modo que o parser leia um único termo atômico em cada posição, em vez de tentar estender
`prog @ pc ⦃ …` para uma expressão maior. Detalhes como esse lembram que, num assistente de
provas, até a notação precisa ser projetada com cuidado.

## 5. Pré-condições mais fracas

Como as regras das instruções são escritas para trás, a pré-condição de cada regra é uma
_função_ da pós-condição. Tornar essa função explícita nos dá o transformador de **pré-condições
mais fracas** (_weakest preconditions_) de Dijkstra:

```lean
def wp (i : Instr) (Q : Assert) : Assert :=
  match i with
  | .MOVI dest val  => fun s => Q (State.updateReg s dest val)
  | .ADD  src  dest => fun s => Q (State.updateReg s dest (s.regs dest + s.regs src))
  | .MUL  src  dest => fun s => Q (State.updateReg s dest (s.regs dest * s.regs src))
  | .MOV  src  dest => fun s => Q (State.updateReg s dest (s.regs src))
  | .LOAD dst  addr => fun s => ∃ v, s.mem (s.regs addr) = some v ∧ Q (State.updateReg s dst v)
  | .STORE src addr => fun s => ∃ old, s.mem (s.regs addr) = some old ∧
                                       Q (State.updateMem s (s.regs addr) (s.regs src))
  | .JNZ _ _        => Q   -- state-preserving; loop structure handled by VCG
```

Para um bloco de instruções sem desvios, a WP é obtida dobrando `wp` da última instrução para a
primeira — a pós-condição flui para trás pelo código:

```lean
def blockWP (instrs : List Instr) (Q : Assert) : Assert :=
  instrs.foldr wp Q
```

isto é, $$\texttt{blockWP}\ [i_1, \ldots, i_n]\ Q = \texttt{wp}\ i_1\ (\texttt{wp}\ i_2\ (\cdots\ (\texttt{wp}\ i_n\ Q)))$$.

O primeiro resultado de correção afirma que `wp` de fato calcula uma pré-condição válida:

```lean
theorem wp_sound
    (prog : List Instr) (pc : ℕ) (i : Instr) (Q : Assert)
    (hfetch : prog.get? pc = some i) :
    ⦃ wp i Q ⦄ prog @ pc ⦃ Q ⦄
```

Para toda instrução exceto `JNZ`, a prova é um único construtor: as regras das instruções foram
projetadas para que suas pré-condições sejam _literalmente_ `wp i Q`. O caso `JNZ` é o
interessante. Aqui `wp` devolve o próprio `Q`, e precisamos mostrar `⦃ Q ⦄ prog @ pc ⦃ Q ⦄` a
partir de regras que só falam de `cond ≠ 0 ∧ Q` e de `cond = 0 ∧ Q`. O truque é uma análise de
casos empacotada como disjunção: pela consequência, `Q` implica
`(cond ≠ 0 ∧ Q) ∨ (cond = 0 ∧ Q)`, e a regra da disjunção combina as duas regras de desvio:

```lean
  | .JNZ cond target =>
    change ⦃ Q ⦄ prog @ pc ⦃ Q ⦄
    apply Triple.consequence
      (P := fun s => (s.regs cond ≠ 0 ∧ Q s) ∨ (s.regs cond = 0 ∧ Q s))
    · intro s hQs
      by_cases h : s.regs cond = 0
      · exact Or.inr ⟨h, hQs⟩
      · exact Or.inl ⟨h, hQs⟩
    · exact Triple.disj (Triple.jnz_taken hfetch) (Triple.jnz_not_taken hfetch)
    · intro s h
      exact h
```

O segundo resultado eleva isso para blocos. Uma lista `instrs` está _alinhada_ com o programa no
deslocamento `pc` quando a `k`-ésima instrução da lista é a instrução em `pc + k` no programa:

```lean
theorem blockWP_sound (instrs : List Instr) (code : Code) (pc : ℕ) (Q : Assert)
    (hcode : ∀ k, instrs.get? k = code.get? (pc + k)) :
    ⦃ blockWP instrs Q ⦄ code @ pc ⦃ Q ⦄
```

A prova é por indução em `instrs`. Para a lista vazia, `blockWP [] Q = Q`, e o alinhamento em
`k = 0` diz que não há instrução em `pc`; logo, a regra Halt se aplica. Para `i :: rest`, o
alinhamento fornece a instrução `i` em `pc` e mostra que `rest` está alinhada em `pc + 1`;
`wp_sound` trata de `i`, a hipótese de indução trata de `rest` e a regra de sequência junta as
duas:

```lean
    exact Triple.seq (wp_sound code pc i (blockWP rest Q) hfetch) (ih (pc + 1) hrest)
```

## 6. Um exemplo completo: incrementar uma célula de memória

Antes de tratar dos desvios, vamos usar o que temos num programa concreto. `incrMem` lê o valor
no endereço guardado em `r0`, soma um a ele e grava o resultado no endereço guardado em `r1`:

```lean
def incrMem : Code :=
  [ Instr.LOAD  (Reg.Name 2) (Reg.Name 0)   -- r2 := mem[r0]
  , Instr.MOVI  (Reg.Name 3) 1              -- r3 := 1
  , Instr.ADD   (Reg.Name 3) (Reg.Name 2)   -- r2 := r2 + r3
  , Instr.STORE (Reg.Name 2) (Reg.Name 1)   -- mem[r1] := r2
  ]
```

A especificação diz: se a célula em `r0` contém `v` e o programa possui a célula em `r1`, então,
depois do programa, a célula em `r1` contém `v + 1`.

```lean
theorem incrMem_correct (v : ℕ) :
    ⦃ fun s => s.mem (s.regs (Reg.Name 0)) = some v ∧
               ∃ old, s.mem (s.regs (Reg.Name 1)) = some old ⦄
    incrMem @ 0
    ⦃ fun s => s.mem (s.regs (Reg.Name 1)) = some (v + 1) ⦄
```

É instrutivo calcular `blockWP incrMem Q` à mão, andando para trás a partir da pós-condição
`Q = (mem[r1] = v + 1)`:

| Antes de…         | a pré-condição é                                          |
| ----------------- | --------------------------------------------------------- |
| (fim do programa) | `mem[r1] = v + 1`                                         |
| `STORE r2, r1`    | `∃ old, mem[r1] = old ∧ r2 = v + 1`                       |
| `ADD r3, r2`      | `∃ old, mem[r1] = old ∧ r2 + r3 = v + 1`                  |
| `MOVI r3, 1`      | `∃ old, mem[r1] = old ∧ r2 + 1 = v + 1`                   |
| `LOAD r2, r0`     | `∃ w, mem[r0] = w ∧ ∃ old, mem[r1] = old ∧ w + 1 = v + 1` |

Cada linha é obtida da linha de cima pelo caso correspondente de `wp`: `STORE` acrescenta a
obrigação de posse de `r1` e troca a célula atualizada por `r2`; `ADD` e `MOVI` substituem
registradores; `LOAD` acrescenta a obrigação de posse de `r0` e introduz o valor lido `w`. A
última linha decorre da pré-condição da especificação escolhendo `w := v`, que é exatamente o que
a prova em Lean faz:

```lean
  apply Triple.consequence
    (P := blockWP incrMem (fun s => s.mem (s.regs (Reg.Name 1)) = some (v + 1)))
  · -- Show user precondition implies blockWP
    intro s ⟨hmem0, old, hmem1⟩
    simp only [blockWP, incrMem, List.foldr, wp,
               State.updateReg, State.updateMem, Heap.update,
               Reg.Name.injEq,
               show (2 : ℕ) ≠ 1 from by decide,
               show (3 : ℕ) ≠ 2 from by decide,
               show (3 : ℕ) ≠ 1 from by decide,
               ↓reduceIte, Function.update_self]
    exact ⟨v, hmem0, old, hmem1, rfl⟩
  · -- Core triple from blockWP_sound
    exact blockWP_sound incrMem incrMem 0 _ (fun k => by simp)
  · -- Postcondition is trivially implied
    intro s hs; exact hs
```

A chamada a `simp` calcula a tabela acima simbolicamente. Os fatos `2 ≠ 1`, `3 ≠ 2` e `3 ≠ 1` são
o que lhe permite simplificar leituras de registradores depois de atualizações — atualizar `r3`
não altera `r1`, e assim por diante. Essa é a principal fonte de trabalho braçal na verificação de
assembly, e é exatamente o tipo de contabilidade que deve ser delegado à automação.

## 7. O gerador de condições de verificação

`blockWP` só trata de código sem desvios. Programas assembly reais desviam, e desvios criam dois
problemas novos: o código deixa de ser uma sequência (um `JNZ` tem dois sucessores), e desvios
para trás criam **laços**, de modo que seguir ingenuamente o fluxo de controle nunca terminaria.

O VCG resolve os dois problemas com duas ideias clássicas.

- **Invariantes de laço como pontos de corte.** O usuário fornece um mapa de contadores de
  programa para asserções: os invariantes dos cabeçalhos de laço. Quando o VCG chega a um desvio
  cujo alvo está anotado, ele não segue o desvio: usa o invariante como pré-condição naquele ponto
  e emite uma _condição de verificação_ (VC) a ser provada separadamente. É a abordagem baseada
  em anotações de Barnett & Leino para programas não estruturados.
- **Combustível.** Para tornar a função estruturalmente recursiva — e, portanto, aceita por Lean
  sem uma prova de terminação —, o VCG recebe um argumento `fuel` que diminui a cada passo. Se o
  combustível acabar, o VCG devolve a pré-condição `False`, que é trivialmente correta; na
  prática, passa-se `fuel ≥ |code|`.

```lean
abbrev InvMap := ℕ → Option Assert

structure VCGResult where
  pre : Assert
  vcs : List Prop

def vcg (code : Code) (Q : Assert) (inv : InvMap) : ℕ → ℕ → VCGResult
  | 0,        _  => { pre := fun _ => False, vcs := [] }
  | fuel + 1, pc =>
    match code.get? pc with
    | none =>
      -- Past the end of code: the postcondition holds by assumption.
      { pre := Q, vcs := [] }
    | some (.JNZ cond target) =>
      match inv target with
      | some I =>
        -- The target is annotated with loop invariant I.
        let fallThrough := vcg code Q inv fuel (pc + 1)
        let vcFall : Prop := ∀ s, I s → s.regs cond = 0 → fallThrough.pre s
        { pre := I
          vcs := vcFall :: fallThrough.vcs }
      | none =>
        -- No annotation: recurse into both branches (sound for forward jumps).
        let taken       := vcg code Q inv fuel target
        let fallThrough := vcg code Q inv fuel (pc + 1)
        let pre : Assert := fun s =>
          (s.regs cond ≠ 0 → taken.pre s) ∧ (s.regs cond = 0 → fallThrough.pre s)
        { pre := pre
          vcs := taken.vcs ++ fallThrough.vcs }
    | some i =>
      -- Non-branching instruction: compute wp and continue.
      let rest := vcg code Q inv fuel (pc + 1)
      { pre := wp i rest.pre, vcs := rest.vcs }
```

Lendo os casos:

- **fim do código** — o programa terminou; logo, a pré-condição é a própria pós-condição;
- **instrução comum** — calcula a pré-condição do resto do código e aplica `wp`, como em
  `blockWP`;
- **desvio sem anotação** — calcula as pré-condições dos dois sucessores e as combina com uma
  análise de casos sobre o registrador de condição. Esse é o tratamento correto para desvios
  _para a frente_ (um `if`);
- **desvio para um alvo anotado** — a pré-condição é o invariante `I`, e a VC `vcFall` diz que,
  quando o laço termina (`cond = 0`), o invariante implica a pré-condição do código que vem depois
  do laço.

O ponto de entrada acrescenta mais uma obrigação: a pré-condição `P` do usuário precisa implicar a
pré-condição calculada para o programa inteiro:

```lean
def vcgCheck (fuel : ℕ) (code : Code) (P Q : Assert) (inv : InvMap) : List Prop :=
  let result := vcg code Q inv fuel 0
  (∀ s, P s → result.pre s) :: result.vcs
```

Para código sem desvios, `vcg` não emite VCs e sua pré-condição é exatamente `blockWP code Q`. A
única obrigação restante é, então, a implicação `P → pre`, que foi o que provamos à mão no exemplo
`incrMem`.

## 8. Correção do VCG

O teorema principal diz que provar todas as VCs é suficiente para obter a tripla:

```lean
theorem vcg_sound (fuel : ℕ) (code : Code) (P Q : Assert) (inv : InvMap)
    (hVCs : ∀ vc ∈ vcgCheck fuel code P Q inv, vc)
    (hInvs : ∀ t I, inv t = some I → ⦃ I ⦄ code @ t ⦃ Q ⦄) :
    ⦃ P ⦄ code @ 0 ⦃ Q ⦄
```

Ele decorre de um lema central sobre `vcg` num `pc` arbitrário, provado por **indução no
combustível**:

```lean
theorem vcg_core_sound (fuel : ℕ) (code : Code) (Q : Assert) (inv : InvMap) (pc : ℕ)
    (hInvs : ∀ t I, inv t = some I → ⦃ I ⦄ code @ t ⦃ Q ⦄)
    (hVCs : ∀ vc ∈ (vcg code Q inv fuel pc).vcs, vc) :
    ⦃ (vcg code Q inv fuel pc).pre ⦄ code @ pc ⦃ Q ⦄
```

A prova segue exatamente a estrutura de `vcg` — bom sinal de que a definição está bem organizada:

- **fuel = 0**: a pré-condição é `False`; qualquer tripla com pré-condição `False` é obtida por
  consequência (_ex falso_) a partir de alguma tripla já existente em `pc` (Halt ou `wp_sound`);
- **nenhuma instrução em `pc`**: a regra Halt;
- **instrução comum**: `wp_sound` para a instrução, a hipótese de indução em `pc + 1` e a regra
  de sequência — exatamente como em `blockWP_sound`;
- **desvio sem anotação**: pela consequência, a pré-condição
  `(cond ≠ 0 → taken.pre) ∧ (cond = 0 → ft.pre)` implica
  `(cond ≠ 0 ∧ taken.pre) ∨ (cond = 0 ∧ ft.pre)`; cada lado da disjunção é tratado por uma regra
  de desvio seguida (via Seq) da hipótese de indução em `target` ou em `pc + 1`;
- **desvio anotado**: mesma forma, mas agora a pré-condição é o invariante `I`. O passo de
  consequência usa a VC `vcFall` para mostrar que `I` implica a disjunção; o ramo que segue em
  frente usa a hipótese de indução em `pc + 1`; e, para o ramo do desvio, _não podemos_ usar a
  hipótese de indução (não percorremos o laço!), de modo que usamos a hipótese `hInvs`:

```lean
          · exact Triple.disj
              (Triple.seq (Triple.jnz_taken h) (hInvs target I hinv))
              (Triple.seq (Triple.jnz_not_taken h) (ih (pc + 1) hVCs_ft))
```

`vcg_sound` é então uma consequência de duas linhas: a cabeça de `vcgCheck` dá `P ⊢ₐ pre`, a
cauda dá as hipóteses de `vcg_core_sound`, e a regra de consequência combina as duas.

## 9. Por que a hipótese `hInvs`?

A parte mais instrutiva do desenvolvimento é a hipótese

```lean
hInvs : ∀ t I, inv t = some I → ⦃ I ⦄ code @ t ⦃ Q ⦄
```

que diz que cada cabeçalho de laço anotado já é sabidamente correto. Por que o VCG não consegue
estabelecer isso sozinho?

Porque `Triple` é uma definição **indutiva**: toda prova é uma árvore de derivação _finita_. Um
laço pode executar um número ilimitado de vezes, e não há construtor em `Triple` que empacote um
número arbitrário de iterações num único passo — não há um análogo da regra do while de Hoare,

$$\frac{\{I \land b\}\ \text{corpo}\ \{I\}}{\{I\}\ \texttt{while}\ b\ \text{do corpo}\ \{I \land \lnot b\}}$$

que é exatamente a regra que transforma um fato sobre _uma_ iteração num fato sobre _todas_
elas. Sem uma regra assim, provar a tripla num cabeçalho de laço exigiria desdobrar o laço para
sempre. O VCG, então, _corta_ o ciclo nos pontos anotados e torna explícita, no tipo do teorema,
a obrigação que resta.

É a mesma divisão de trabalho encontrada em ferramentas como Why3, KeY ou Frama-C/WP: o usuário
fornece invariantes, a ferramenta gera as VCs dos caminhos acíclicos entre eles, e a correção dos
pontos anotados é uma obrigação à parte. Há outros projetos possíveis, cada um com suas vantagens
e desvantagens:

- **acrescentar uma regra de laço a `Triple`** — laços passam a fazer parte da lógica, ao custo
  de um conjunto de regras e de um argumento de correção mais complexos;
- **desdobramento limitado por combustível** — provar a correção de execuções de no máximo `k`
  passos, o que é mais fraco que a correção parcial;
- **raciocínio circular (_assume-guarantee_)** — assumir o invariante no desvio para trás e
  justificá-lo depois, o que exige coindução ou um ponto fixo modal/indexado por passos.

Manter `hInvs` como hipótese explícita é a escolha mais transparente para um tutorial: não altera
a lógica e mostra exatamente onde é necessária a intuição do usuário (o invariante).

## 10. O que está provado e os próximos passos

Vale a pena ser preciso sobre as garantias. Os teoremas `wp_sound`, `blockWP_sound`,
`vcg_core_sound` e `vcg_sound` afirmam que o que o cálculo de WP e o VCG calculam é **derivável
no sistema de provas** `Triple`. Em outras palavras, o VCG é correto _em relação à lógica de
Hoare_. O desenvolvimento **não** contém um teorema que relacione `Triple` à semântica
operacional `Eval` — um enunciado da forma "se `⦃ P ⦄ code @ pc ⦃ Q ⦄` é derivável e a máquina
executa a partir de um estado que satisfaz `P`, então todo estado final satisfaz `Q`".

Esse teorema de correção semântica é o próximo passo natural, e elaborá-lo é um excelente
exercício. Ele também obriga a revisitar várias decisões de projeto:

1. `Eval` não tem regra para `MOVI`; a instrução existe na sintaxe e na lógica, mas não na
   semântica;
2. o índice de `Eval` registra o contador de programa _depois_ de um passo, mas não o de _antes_;
   assim, a relação, como está enunciada, não consegue expressar "um passo a partir de `pc`";
3. o significado de uma tripla precisa ser dado em termos de _execuções_ — por exemplo, a
   alcançabilidade do fim do programa —, e então as regras `Seq` (que aceita um `pc'` arbitrário)
   e `Halt` precisam ser justificadas em relação a esse significado;
4. a regra de frame só é correta para instruções _locais_ — que tocam apenas a memória possuída
   pela pré-condição —; por isso, as regras de memória precisam ser enunciadas em termos da área
   de memória usada pela instrução (`a ↦ v`), e não do heap inteiro.

Esses pontos são as dificuldades clássicas das lógicas de programas para código de baixo nível, e
são exatamente o que os artigos das referências abaixo tratam em cenários realistas. O tamanho
reduzido deste desenvolvimento faz dele um bom laboratório para experimentar com eles.

## Referências

- C. A. R. Hoare. _An Axiomatic Basis for Computer Programming_. CACM, 1969.
- E. W. Dijkstra. _A Discipline of Programming_. Prentice-Hall, 1976.
- J. C. Reynolds. _Separation Logic: A Logic for Shared Mutable Data Structures_. LICS, 2002.
- P. O'Hearn, J. Reynolds e H. Yang. _Local Reasoning about Programs that Alter Data
  Structures_. CSL, 2001.
- M. Myreen e M. Gordon. _Hoare Logic for Realistically Modelled Machine Code_. TACAS, 2007.
- M. Barnett e K. R. M. Leino. _Weakest-Precondition of Unstructured Programs_. PASTE, 2005.
- T. Nipkow e G. Klein. _Concrete Semantics with Isabelle/HOL_. Springer, 2014.
- A. W. Appel et al. _Program Logics for Certified Compilers_. Cambridge University Press, 2014.
- J.-C. Filliâtre e A. Paskevich. _Why3 — Where Programs Meet Provers_. ESOP, 2013.
