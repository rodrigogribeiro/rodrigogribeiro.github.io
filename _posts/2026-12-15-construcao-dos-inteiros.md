---
layout: post
lang: pt-BR
alt_url: /blog/2026/constructing-the-integers/
permalink: /pt/blog/2026/construcao-dos-inteiros/
title: "Construindo os conjuntos numéricos em Agda, parte 1: os inteiros"
description: "Como os inteiros são construídos a partir de pares de números naturais, e o que é preciso para formalizar a construção em Agda: quocientes, operações bem definidas, ordem e enumerabilidade."
date: 2026-12-15
tags: [Agda, formalização, conjuntos numéricos, inteiros]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

> "Deus criou os números inteiros; todo o resto é obra do homem."
>
> Leopold Kronecker (1823–1891)

Este é o primeiro post de uma série sobre a **construção dos conjuntos numéricos**: partindo
dos números naturais, construímos os inteiros, os racionais e os reais, e formalizamos cada
passo em Agda. A série segue o sumário do livro _A Construção dos Números_, de Jamil Ferreira
(SBM), que apresenta essas construções para estudantes de graduação; a formalização tem um
módulo Agda para cada capítulo do livro.

| Post         | Construção                               | Capítulo do livro |
| ------------ | ---------------------------------------- | ----------------- |
| **1 (este)** | ℤ como pares de números naturais         | 3                 |
| 2            | ℚ como pares de inteiros (frações)       | 4                 |
| 3            | ℝ como cortes de Dedekind de racionais   | 5                 |
| 4            | ℝ como sequências de Cauchy de racionais | além do livro     |

Todo trecho de código Agda abaixo foi copiado literalmente da formalização, verificada pelo
Agda 2.7.0.1 com a biblioteca padrão 2.2. O desenvolvimento completo, incluindo um `flake.nix`
que instala tudo o que é necessário para verificá-lo, está na pasta
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
do repositório deste site.

## O ponto de partida: os números naturais

O capítulo 2 da formalização define os números naturais do zero (não usamos o ℕ da biblioteca padrão) e prova, a partir dos axiomas de Peano, todas as propriedades de que precisamos. As
definições são as usuais:

```haskell
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ
```

```haskell
_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)
```

e a ordem é definida por "somar algo":

```haskell
_≤_ : ℕ → ℕ → Set
m ≤ n = ∃[ k ] (m + k ≡ n)
```

A partir dessas definições, o capítulo prova as leis usuais (associatividade, comutatividade,
cancelamento, distributividade, a ordem é total e compatível com as operações, o princípio da
boa ordenação, …) e as empacota como um _semianel comutativo_ da biblioteca padrão de Agda. Esse
último passo compensa imediatamente: ele nos dá um **resolvedor de anéis** (_ring solver_), um
procedimento que prova automaticamente qualquer identidade polinomial entre números naturais.
Vamos usá-lo bastante.

## Por que pares?

Em ℕ, a equação $$a + x = b$$ só tem solução quando $$a \le b$$: a subtração é parcial. Os
inteiros são o que obtemos ao acrescentar as soluções que faltam. A ideia da construção é
representar a "diferença" $$a - b$$, que pode não existir em ℕ, pelo próprio **par**
$$(a, b)$$.

Pares diferentes devem então representar o mesmo inteiro: $$(3, 0)$$, $$(4, 1)$$ e $$(10, 7)$$
representam $$3$$, e $$(0, 4)$$, $$(1, 5)$$ representam $$-4$$ (são exatamente os pares da capa
do livro). Quando $$(a, b)$$ e $$(c, d)$$ representam o mesmo inteiro? Quando
$$a - b = c - d$$, mas ainda não podemos escrever a subtração. O truque é passar os termos para
o outro lado:

$$
(a, b) \sim (c, d) \iff a + d = c + b .
$$

Essa é uma **relação de equivalência**, e um inteiro é uma **classe de equivalência** de pares:
$$\mathbb{Z} = (\mathbb{N} \times \mathbb{N}) / \sim$$.

## Quocientes em Agda

Agda não tem tipos quociente (sem extensões como o Cubical Agda). A forma usual de formalizar
um quociente é um **setoide**: mantemos os pares como elementos e usamos a relação de
equivalência _como a igualdade_ do novo tipo. O capítulo 1 da formalização define setoides e
mostra a correspondência entre relações de equivalência e partições. No capítulo 3, um inteiro
é simplesmente um par, escrito `a ⊖ b`, e `_≈_` é a relação acima:

```haskell
infix 6 _⊖_
record ℤ : Set where
  constructor _⊖_
  field
    pos : ℕ   -- the pair (pos , neg) represents pos − neg
    neg : ℕ
open ℤ public

-- (a , b) ~ (c , d)  ⇔  a + d = c + b.
-- It is a record, rather than a plain definition, so that Agda can infer
-- the integers involved from the type of a proof.
infix 4 _≈_
record _≈_ (x y : ℤ) : Set where
  constructor ≈ᶻ
  field
    unwrap : pos x N.+ neg y ≡ pos y N.+ neg x
open _≈_ public
```

Por que um `record` para `_≈_`, em vez de simplesmente definir `x ≈ y = …`? Com uma definição
simples, o Agda não consegue recuperar os inteiros `x` e `y` a partir do tipo de uma prova
`p : x ≈ y`, porque a definição é computada. Records são construtores de tipos _injetivos_, de
modo que os argumentos podem ser inferidos. Essa pequena mudança tira muito ruído de todas as
provas.

A parte interessante de "isto é uma relação de equivalência" é a transitividade: de
$$a + d = c + b$$ e $$c + f = e + d$$ precisamos obter $$a + f = e + b$$. Somamos as duas
equações e cancelamos $$c + d$$ dos dois lados; o resolvedor cuida dos rearranjos:

```haskell
≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {a ⊖ b} {c ⊖ d} {e ⊖ f} (≈ᶻ p) (≈ᶻ q) = ≈ᶻ (N.+-cancelʳ (c N.+ d) (begin
  (a N.+ f) N.+ (c N.+ d)   ≡⟨ solve #4 (λ a f c d → (a :+ f) :+ (c :+ d) := (a :+ d) :+ (c :+ f)) refl a f c d ⟩
  (a N.+ d) N.+ (c N.+ f)   ≡⟨ cong₂ N._+_ p q ⟩
  (c N.+ b) N.+ (e N.+ d)   ≡⟨ solve #4 (λ c b e d → (c :+ b) :+ (e :+ d) := (e :+ b) :+ (c :+ d)) refl c b e d ⟩
  (e N.+ b) N.+ (c N.+ d)   ∎))
  where open ≡-Reasoning
```

## As operações, e por que estão bem definidas

As operações decorrem do que $$(a, b)$$ deve representar. Como
$$(a - b) + (c - d) = (a + c) - (b + d)$$ e $$(a - b)(c - d) = (ac + bd) - (ad + bc)$$,
definimos:

```haskell
-- 3.2.1 Addition and the additive inverse
_+_ : ℤ → ℤ → ℤ
(a ⊖ b) + (c ⊖ d) = (a N.+ c) ⊖ (b N.+ d)

-_ : ℤ → ℤ
- (a ⊖ b) = b ⊖ a

_-_ : ℤ → ℤ → ℤ
x - y = x + (- y)

-- 3.2.2 Multiplication
_*_ : ℤ → ℤ → ℤ
(a ⊖ b) * (c ⊖ d) = (a N.* c N.+ b N.* d) ⊖ (a N.* d N.+ b N.* c)
```

Mas essas são operações sobre _pares_. Para serem operações sobre _inteiros_ (isto é, sobre classes) elas não podem depender dos representantes escolhidos: se $$x \sim x'$$, então
$$x \cdot y \sim x' \cdot y$$. Esse é o passo que a apresentação informal às vezes trata
rapidamente, e a formalização o torna inevitável. Eis a prova para a multiplicação (no
argumento da esquerda; o da direita segue pela comutatividade): a hipótese
$$a + b' = a' + b$$ é multiplicada por $$c$$ e por $$d$$, e todo o resto é uma identidade
polinomial:

```haskell
-- Compatibility in the left argument; the right one follows by commutativity.
*-congʳ : ∀ {x x′} y → x ≈ x′ → x * y ≈ x′ * y
*-congʳ {a ⊖ b} {a′ ⊖ b′} (c ⊖ d) (≈ᶻ p) = ≈ᶻ (begin
  (a N.* c N.+ b N.* d) N.+ (a′ N.* d N.+ b′ N.* c)
    ≡⟨ solve #6 (λ a b c d a′ b′ →
         (a :* c :+ b :* d) :+ (a′ :* d :+ b′ :* c) := (a :+ b′) :* c :+ (a′ :+ b) :* d) refl a b c d a′ b′ ⟩
  (a N.+ b′) N.* c N.+ (a′ N.+ b) N.* d
    ≡⟨ cong₂ (λ u v → u N.* c N.+ v N.* d) p (sym p) ⟩
  (a′ N.+ b) N.* c N.+ (a N.+ b′) N.* d
    ≡⟨ solve #6 (λ a b c d a′ b′ →
         (a′ :+ b) :* c :+ (a :+ b′) :* d := (a′ :* c :+ b′ :* d) :+ (a :* d :+ b :* c)) refl a b c d a′ b′ ⟩
  (a′ N.* c N.+ b′ N.* d) N.+ (a N.* d N.+ b N.* c) ∎)
  where open ≡-Reasoning
```

## As leis de anel, por computação

Com as operações definidas, cada lei algébrica de ℤ vira uma identidade entre números naturais.
Por exemplo, a associatividade da multiplicação: desdobrando os dois lados, precisamos verificar
uma identidade polinomial em seis variáveis, e o resolvedor faz isso:

```haskell
*-assoc : ∀ x y z → (x * y) * z ≈ x * (y * z)
*-assoc (a ⊖ b) (c ⊖ d) (e ⊖ f) = ≈ᶻ (solve #6
  (λ a b c d e f →
     ((a :* c :+ b :* d) :* e :+ (a :* d :+ b :* c) :* f)
       :+ (a :* (c :* f :+ d :* e) :+ b :* (c :* e :+ d :* f))
     := (a :* (c :* e :+ d :* f) :+ b :* (c :* f :+ d :* e))
       :+ ((a :* c :+ b :* d) :* f :+ (a :* d :+ b :* c) :* e))
  refl a b c d e f)
```

Todas as leis de um anel comutativo são provadas assim e depois empacotadas como um
`CommutativeRing` da biblioteca padrão, o que, por sua vez, nos dá um resolvedor de anéis
**para ℤ**, usado intensamente no próximo post.

### Uma nota de engenharia: operações opacas

Há uma sutileza que só aparece numa formalização. Se o Agda puder desdobrar `_*_` sempre que
compara dois termos, expressões sobre inteiros viram silenciosamente expressões grandes sobre
naturais, e a verificação fica cada vez mais lenta nos capítulos seguintes. Por isso as
operações são declaradas `opaque` (um recurso recente do Agda): fora das provas que as desdobram
explicitamente (`unfolding`), os inteiros só podem ser manipulados por meio dos lemas.

Isso cria um novo problema: o resolvedor precisa _calcular_ com os coeficientes dos polinômios
que normaliza (ele precisa saber que $$1 + (-1) = 0$$). A solução é dar ao resolvedor suas
próprias cópias transparentes das operações, junto com a prova de que a função identidade é um
homomorfismo de anéis das cópias para as operações opacas:

```haskell
coefficients⟶ℤ : Coefficients.rawRing -Raw-AlmostCommutative⟶ ℤ-almostCommutativeRing
coefficients⟶ℤ = record
  { ⟦_⟧ = λ x → x
  ; +-homo = +ᶜ≈+ ; *-homo = *ᶜ≈* ; -‿homo = -ᶜ≈-
  ; 0-homo = ≈-refl ; 1-homo = ≈-refl }
```

Nos racionais, o mesmo truque, aplicado mais uma vez, reduziu o tempo de verificação de um
capítulo de vários minutos para alguns segundos.

## Todo inteiro é n ou −(n+1)

Cada classe tem um representante mais simples: $$(n, 0)$$ ou $$(0, n+1)$$. Essa forma normal é
usada sempre que precisamos argumentar por casos sobre o sinal:

```haskell
data Sign (x : ℤ) : Set where
  nonneg : ∀ n → x ≈ ⁺ n         → Sign x
  negsuc : ∀ n → x ≈ -[ suc n ]  → Sign x

-- `sign` is opaque, like `compare`: it is used by case analysis only.
opaque
  sign : ∀ x → Sign x
  sign (a ⊖ b) with N.compare a b
  ... | N.tri< (k , e) = negsuc k (≈ᶻ (trans (N.+-suc a k) e))
  ... | N.tri≈ refl    = nonneg 0 (≈ᶻ (N.+-identityʳ a))
  ... | N.tri> (k , e) = nonneg (suc k) (≈ᶻ (begin
          a N.+ 0         ≡⟨ N.+-identityʳ a ⟩
          a               ≡⟨ sym e ⟩
          suc (b N.+ k)   ≡⟨ cong suc (N.+-comm b k) ⟩
          suc k N.+ b     ∎))
    where open ≡-Reasoning
```

Por exemplo, ℤ **não tem divisores de zero**: a prova reduz cada uma das quatro combinações de
sinais ao fato correspondente sobre ℕ:

```haskell
*-zero-divisors : ∀ x y → x * y ≈ 0ℤ → x ≈ 0ℤ ⊎ y ≈ 0ℤ
```

## A ordem

Mais uma vez, transferimos uma definição de "diferenças" para somas: $$a - b \le c - d$$ vira

```haskell
record _≤_ (x y : ℤ) : Set where
  constructor ≤ᶻ
  field
    unwrap≤ : pos x N.+ neg y N.≤ pos y N.+ neg x
```

Uma caracterização conveniente, usada em quase toda prova sobre a ordem, diz que
$$x \le y$$ exatamente quando $$y$$ é $$x$$ mais um número natural:

```haskell
≤⇒∃ : ∀ {x y} → x ≤ y → ∃[ k ] (y ≈ x + ⁺ k)
```

A partir dela, o capítulo prova que ≤ é uma ordem total, compatível com a adição e com a
multiplicação por inteiros não negativos, que não há inteiro estritamente entre $$x$$ e
$$x + 1$$ e (essencial para o próximo post) que um **fator positivo pode ser cancelado**:

```haskell
*-cancelʳ-≤-pos : ∀ {z} → Pos z → ∀ {x y} → x * z ≤ y * z → x ≤ y
*-cancelʳ-≤-pos 0<z {x} {y} le = ≮⇒≥ λ y<x → ≤⇒≯ le (*-monoʳ-<-pos 0<z y<x)
```

## Conjuntos enumeráveis

A seção 3.4 do livro trata de conjuntos enumeráveis e da Hipótese do Contínuo. Para conjuntos
quociente, "enumerável" precisa ser enunciado a menos da relação de equivalência:

```haskell
record Countable : Set (a Level.⊔ ℓ) where
  field
    list     : ℕ → A
    complete : ∀ x → ∃[ n ] (list n ∼ x)

record Enumerable : Set (a Level.⊔ ℓ) where
  field
    to       : ℕ → A                     -- the n-th element
    from     : A → ℕ                     -- the position of an element
    from-cong : ∀ {x y} → x ∼ y → from x ≡ from y
    from∘to  : ∀ n → from (to n) ≡ n
    to∘from  : ∀ x → to (from x) ∼ x
```

Os inteiros são **enumeráveis**: a lista $$0, -1, 1, -2, 2, \ldots$$ é uma bijeção
$$\mathbb{N} \to \mathbb{Z}$$. Sua definição usa a paridade da posição:

```haskell
toP : ∀ {n} → Parity n → ℤ
toP (even k) = ⁺ k
toP (odd k)  = -[ suc k ]

to : ℕ → ℤ
to n = toP (parity n)
```

e a formalização prova que ela é uma bijeção compatível com $$\sim$$. Da mesma forma, os pares
de números naturais podem ser listados ao longo das diagonais, a lista que, no próximo post,
mostra que os racionais também são enumeráveis:

```haskell
next : ℕ × ℕ → ℕ × ℕ
next (zero  , b) = suc b , 0
next (suc a , b) = a , suc b

unpair : ℕ → ℕ × ℕ
unpair zero    = 0 , 0
unpair (suc n) = next (unpair n)
```

Nem todo conjunto é enumerável. O **teorema de Cantor** diz que as sequências binárias infinitas
(equivalentemente, os subconjuntos de ℕ) não podem ser listadas: dada qualquer lista, a
sequência que difere do $$n$$-ésimo elemento na posição $$n$$ não está nela.

```haskell
cantor : ¬ Countable (≡-setoid (ℕ → Bool))
cantor c = diagonal-differs (proj₂ (complete d))
  where
    open Countable c
    d : ℕ → Bool
    d n = not (list n n)
    diagonal-differs : ∀ {m} → list m ≡ d → ⊥
    diagonal-differs {m} e with list m m | cong (λ f → f m) e
    ... | true  | ()
    ... | false | ()
```

Esse é o ponto de partida da **Hipótese do Contínuo**: existe um conjunto de tamanho
estritamente entre o dos naturais e o das sequências binárias (ou dos reais)? Gödel e Cohen
mostraram que a pergunta não pode ser decidida a partir dos axiomas usuais da teoria dos
conjuntos. Vamos enunciá-la formalmente no post sobre os números reais.

## O que vem a seguir

Com ℤ em mãos (um anel comutativo sem divisores de zero, com uma ordem total compatível), o próximo post constrói os **números racionais** como frações de inteiros: o mesmo padrão de pares
e uma relação de equivalência, agora com um corpo como resultado, e com o primeiro encontro
sério com os limites da computação dentro de um assistente de provas.

## Referências

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Landau. _Foundations of Analysis_. Chelsea, 1951.
- The Agda Team. _Agda documentation: opaque definitions_.
