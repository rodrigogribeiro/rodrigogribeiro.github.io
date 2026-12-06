---
layout: post
lang: pt-BR
alt_url: /blog/2026/fixed-point-theorems/
permalink: /pt/blog/2026/teoremas-de-ponto-fixo/
title: "Teoremas de ponto fixo e suas aplicações: Knaster–Tarski e Banach em Agda"
description: "Dois teoremas clássicos de ponto fixo — Knaster–Tarski, para funções monótonas em reticulados completos, e Banach, para contrações em espaços métricos completos — com demonstrações, formalizações em Agda e uma aplicação de cada um."
date: 2026-12-08
tags: [Agda, pontos fixos, teoria da ordem, espaços métricos, formalização]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

Pontos fixos estão por toda parte na ciência da computação. O significado de uma definição
recursiva, a semântica de um laço `while`, o conjunto de estados alcançáveis por um programa, o
resultado de uma análise de fluxo de dados, os elementos de um tipo indutivo: todos são pontos
fixos de alguma função, isto é, soluções de uma equação da forma $$x = f(x)$$.

Dois teoremas explicam _por que_ essas soluções existem, e o fazem de maneiras bem diferentes:

- o **teorema de Knaster–Tarski** trata de _ordem_: uma função monótona num reticulado completo
  tem um menor (e um maior) ponto fixo;
- o **teorema do ponto fixo de Banach** trata de _distância_: uma contração num espaço métrico
  completo tem exatamente um ponto fixo, e iterar a função a partir de qualquer ponto converge para
  ele.

Para cada teorema, este post apresenta o enunciado e a demonstração, depois uma formalização em
Agda e, por fim, uma aplicação. As duas formalizações também nos dão dois princípios de raciocínio
que aparecem o tempo todo na teoria de linguagens de programação: a **indução de Park**, para
menores pontos fixos, e o **princípio do ponto fixo único**, para contrações.

Todo o código Agda deste post foi verificado com o Agda 2.7.0.1 e a biblioteca padrão 2.3, usando
a opção `--safe` (sem postulados e sem recursos inseguros). Os arquivos completos —
`KnasterTarski.agda`, `Reachability.agda` e `Banach.agda` — estão na pasta
[`assets/code/fixed-points`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/fixed-points) do repositório deste site.

## Parte I — O teorema de Knaster–Tarski

### Reticulados completos e funções monótonas

Uma **ordem parcial** $$(L, \le)$$ é um conjunto com uma relação reflexiva, transitiva e
antissimétrica. Ela é um **reticulado completo** quando _todo_ subconjunto $$S \subseteq L$$ tem
um maior limitante inferior (um _ínfimo_) $$\bigwedge S$$ e um menor limitante superior (um
_supremo_) $$\bigvee S$$. Na verdade, basta exigir todos os ínfimos: o supremo de $$S$$ é o ínfimo
do conjunto de seus limitantes superiores.

Alguns exemplos:

- os subconjuntos de um conjunto $$A$$, ordenados por inclusão, em que ínfimos são interseções e
  supremos são uniões — o exemplo mais importante na ciência da computação;
- o intervalo real $$[0, 1]$$ com a ordem usual;
- os números naturais ordenados pela divisibilidade, em que ínfimos são máximos divisores comuns,
  supremos são mínimos múltiplos comuns e $$0$$ é o maior elemento.

Uma função $$f : L \to L$$ é **monótona** quando $$x \le y$$ implica $$f(x) \le f(y)$$. Dizemos
que $$x$$ é um **ponto pré-fixo** de $$f$$ quando $$f(x) \le x$$, um **ponto pós-fixo** quando
$$x \le f(x)$$ e um **ponto fixo** quando $$f(x) = x$$.

### O teorema e sua demonstração

> **Teorema (Knaster–Tarski).** Seja $$L$$ um reticulado completo e $$f : L \to L$$ uma função
> monótona. Então $$f$$ tem um menor ponto fixo, dado por
> $$\mu f = \bigwedge \{ x \in L \mid f(x) \le x \}$$, e um maior ponto fixo, dado por
> $$\nu f = \bigvee \{ x \in L \mid x \le f(x) \}$$. Além disso, o conjunto dos pontos fixos de
> $$f$$ é, ele próprio, um reticulado completo.

Knaster provou o resultado para o reticulado dos subconjuntos de um conjunto em 1928; Tarski provou
a versão geral, junto com o fato de que os pontos fixos formam um reticulado completo, em 1955.
Vamos provar a parte sobre o menor ponto fixo; o maior ponto fixo é obtido por dualidade, trocando
$$\le$$ por $$\ge$$ e ínfimos por supremos.

Seja $$P = \{ x \mid f(x) \le x \}$$ o conjunto dos pontos pré-fixos e $$\mu = \bigwedge P$$.

1. **$$\mu$$ é um ponto pré-fixo.** Tome qualquer $$x \in P$$. Como $$\mu$$ é um limitante
   inferior de $$P$$, temos $$\mu \le x$$; pela monotonicidade, $$f(\mu) \le f(x)$$; e, como
   $$x \in P$$, $$f(x) \le x$$. Logo, $$f(\mu) \le x$$ para todo $$x \in P$$, isto é, $$f(\mu)$$ é um
   limitante inferior de $$P$$. Como $$\mu$$ é o _maior_ limitante inferior, $$f(\mu) \le \mu$$.
2. **$$\mu$$ é um ponto pós-fixo.** Aplicando $$f$$ à desigualdade do passo 1, obtemos
   $$f(f(\mu)) \le f(\mu)$$; logo, $$f(\mu) \in P$$. Como $$\mu$$ é um limitante inferior de $$P$$,
   $$\mu \le f(\mu)$$.
3. **$$\mu$$ é um ponto fixo**, pela antissimetria.
4. **$$\mu$$ é o menor ponto fixo.** Todo ponto fixo é, em particular, um ponto pré-fixo; logo,
   está acima de $$\mu$$.

O coração do argumento é a propriedade usada nos passos 2 e 4, que merece um nome:

$$
\frac{f(x) \le x}{\mu f \le x}\quad(\text{indução de Park})
$$

Para mostrar que o menor ponto fixo está abaixo de algum $$x$$, basta mostrar que $$x$$ é fechado
sob $$f$$. Quando $$L$$ é um reticulado de conjuntos, isso não é outra coisa senão o **princípio de
indução**: para mostrar que todo elemento de um conjunto definido indutivamente tem uma
propriedade, mostre que a propriedade é fechada sob as regras. Dualmente, a regra
$$x \le f(x) \Rightarrow x \le \nu f$$ é o princípio de **coindução**.

Note que a demonstração _não_ é uma iteração: ela define $$\mu$$ de uma só vez, como o ínfimo de
um conjunto possivelmente enorme. Quando $$f$$ também preserva supremos de cadeias crescentes (é
_contínua_), o teorema de Kleene dá a caracterização mais computacional
$$\mu f = \bigvee_{n} f^n(\bot)$$, que é como analisadores estáticos de fato calculam pontos fixos.

### Formalização em Agda

Representamos um reticulado completo por seu suporte, sua ordem e uma operação `⋀` que calcula o
ínfimo de qualquer "subconjunto", em que um subconjunto do suporte é um predicado
`Carrier → Set ℓ`. A antissimetria é enunciada em relação à igualdade proposicional `_≡_` de Agda.

```haskell
-- A complete lattice, presented by its order and arbitrary meets.
-- A "subset" of the carrier is a predicate Carrier → Set ℓ.
record CompleteLattice (c ℓ : Level) : Set (suc (c ⊔ ℓ)) where
  infix 4 _≤_
  field
    Carrier : Set c
    _≤_     : Carrier → Carrier → Set ℓ
    ≤-refl  : ∀ {x} → x ≤ x
    ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    ⋀       : (Carrier → Set ℓ) → Carrier
    -- ⋀ S is a lower bound of S ...
    ⋀-lower : ∀ (S : Carrier → Set ℓ) {x} → S x → ⋀ S ≤ x
    -- ... and the greatest one.
    ⋀-greatest : ∀ (S : Carrier → Set ℓ) {y} → (∀ {x} → S x → y ≤ x) → y ≤ ⋀ S
```

Exigimos apenas os ínfimos, o que, como vimos, basta para definir um reticulado completo. O
teorema é então uma transcrição direta da demonstração. O menor ponto fixo é o ínfimo dos pontos
pré-fixos, e a indução de Park é simplesmente o fato de o ínfimo ser um limitante inferior:

```haskell
module KnasterTarski {c ℓ} (L : CompleteLattice c ℓ) where
  open CompleteLattice L

  Monotone : (Carrier → Carrier) → Set (c ⊔ ℓ)
  Monotone f = ∀ {x y} → x ≤ y → f x ≤ f y

  module _ (f : Carrier → Carrier) (mono : Monotone f) where

    -- x is a pre-fixed point of f when f x ≤ x.
    PreFixed : Carrier → Set ℓ
    PreFixed x = f x ≤ x

    -- The least fixed point: the meet of all pre-fixed points.
    μ : Carrier
    μ = ⋀ PreFixed

    -- Park induction: μ is below every pre-fixed point.
    park : ∀ {x} → f x ≤ x → μ ≤ x
    park = ⋀-lower PreFixed
```

Os passos 1–4 da demonstração viram quatro definições curtas. A prova de `μ-pre` é literalmente o
passo 1: para todo ponto pré-fixo `x`, `f μ ≤ f x ≤ x`.

```haskell
    -- μ is itself a pre-fixed point ...
    μ-pre : f μ ≤ μ
    μ-pre = ⋀-greatest PreFixed (λ fx≤x → ≤-trans (mono (park fx≤x)) fx≤x)

    -- ... and a post-fixed point, because f μ is a pre-fixed point.
    μ-post : μ ≤ f μ
    μ-post = park (mono μ-pre)

    -- Knaster–Tarski: μ is a fixed point ...
    μ-fixed : f μ ≡ μ
    μ-fixed = ≤-antisym μ-pre μ-post

    -- ... and the least one.
    μ-least : ∀ {x} → f x ≡ x → μ ≤ x
    μ-least {x} fx≡x = park (subst (λ y → f x ≤ y) fx≡x ≤-refl)
```

Assistentes de provas são bons em expor hipóteses escondidas, e este nos reserva uma surpresa
interessante.

### Um desvio: o tamanho dos subconjuntos

A instância mais importante do teorema é o reticulado dos subconjuntos de um conjunto `A`, isto é,
dos predicados `A → Set`. O ínfimo de uma família `S` de predicados é a sua interseção: `a`
pertence ao ínfimo quando pertence a todos os predicados de `S`. Vamos tentar defini-lo:

```haskell
⋀ : {A : Set} → ((A → Set) → Set) → (A → Set)
⋀ S a = ∀ (P : _) → S P → P a
```

Agda rejeita essa definição:

```text
Set₁ != Set
when checking that the expression ∀ P → S P → P a has type Set
```

A interseção quantifica sobre _todos_ os predicados `P : A → Set`, e essa coleção vive em `Set₁`,
um universo acima de `Set`. Um ínfimo sobre subconjuntos de `A → Set` teria de ser um subconjunto
do mesmo tamanho, e isso exige **impredicatividade**: a capacidade de quantificar sobre um tipo ao
definir um elemento desse mesmo tipo. Os universos de Agda são predicativos; por isso, o
reticulado dos subconjuntos não é uma instância de `CompleteLattice` sem axiomas adicionais (como o
_propositional resizing_) ou opções inseguras (como `--type-in-type`). Assistentes de provas com um
tipo impredicativo de proposições, como Rocq e Lean, não têm esse problema: na Mathlib de Lean, por
exemplo, o menor ponto fixo de uma função monótona é definido para qualquer reticulado completo,
inclusive o de conjuntos.

Há, porém, uma saída mais idiomática em Agda. **Tipos indutivos são menores pontos fixos tomados
como primitivos.** Em vez de construir o menor ponto fixo como um ínfimo, nós o declaramos como uma
família indutiva e provamos que ela tem exatamente as propriedades dadas por Knaster–Tarski. Essa é
a nossa aplicação.

### Aplicação: alcançabilidade e invariantes indutivos

Considere um sistema de transições com um conjunto de estados $$S$$, um conjunto de estados
iniciais $$\mathit{Init} \subseteq S$$ e uma relação de transição $$\to$$. O conjunto dos **estados
alcançáveis** é o menor ponto fixo de

$$
F(X) = \mathit{Init} \cup \{ s' \mid s \in X,\ s \to s' \},
$$

uma função monótona sobre os subconjuntos de $$S$$. Knaster–Tarski garante que o menor ponto fixo
existe, e a indução de Park dá o princípio fundamental de prova para propriedades de segurança: se
um conjunto de estados $$I$$ contém os estados iniciais e é fechado sob as transições, isto é,
$$F(I) \subseteq I$$, então **todo estado alcançável está em $$I$$**. Um tal $$I$$ é chamado de
_invariante indutivo_. (Os invariantes de laço do
[post anterior](/pt/blog/2026/logica-de-separacao-assembly-lean/) são um caso particular.)

Em Agda, definimos `F` sobre predicados e provamos que ela é monótona:

```haskell
module _ {a : Level} {S : Set a} (Init : S → Set a) (Step : S → S → Set a) where

  -- Predicates on states, ordered by inclusion.
  Pred : Set _
  Pred = S → Set a

  _⊆_ : Pred → Pred → Set a
  P ⊆ Q = ∀ {s} → P s → Q s

  -- One application of the rules: initial states, plus successors of X.
  F : Pred → Pred
  F X s = Init s ⊎ Σ S (λ s′ → X s′ × Step s′ s)

  F-mono : ∀ {X Y} → X ⊆ Y → F X ⊆ F Y
  F-mono X⊆Y (inj₁ i)              = inj₁ i
  F-mono X⊆Y (inj₂ (s′ , x , st))  = inj₂ (s′ , X⊆Y x , st)
```

Os estados alcançáveis são uma família indutiva, com um construtor para cada parte de `F`:

```haskell
  -- Reachable states, as an inductive family.
  data Reach : Pred where
    init : ∀ {s}    → Init s → Reach s
    step : ∀ {s′ s} → Reach s′ → Step s′ s → Reach s
```

Agora provamos que `Reach` tem as propriedades do menor ponto fixo. Seus _construtores_ dizem que
ela é um ponto pré-fixo, e seu _eliminador_ — a função recursiva `Reach-least`, definida por
casamento de padrões — é exatamente a indução de Park:

```haskell
  -- Reach is a pre-fixed point of F: the constructors.
  Reach-pre : F Reach ⊆ Reach
  Reach-pre (inj₁ i)             = init i
  Reach-pre (inj₂ (_ , r , st))  = step r st

  -- Reach is below every pre-fixed point of F: the eliminator (Park induction).
  Reach-least : ∀ {X} → F X ⊆ X → Reach ⊆ X
  Reach-least FX⊆X (init i)    = FX⊆X (inj₁ i)
  Reach-least FX⊆X (step r st) = FX⊆X (inj₂ (_ , Reach-least FX⊆X r , st))

  -- Hence Reach is a fixed point: it is also a post-fixed point.
  Reach-post : Reach ⊆ F Reach
  Reach-post = Reach-least (F-mono Reach-pre)
```

Note que `Reach-post` é provado exatamente como `μ-post` foi no teorema abstrato: por indução de
Park aplicada a `F Reach`. A família indutiva satisfaz, portanto, a caracterização do menor ponto
fixo, sem jamais formar o ínfimo impredicativo.

O princípio dos invariantes é então uma consequência imediata da indução de Park:

```haskell
  -- The invariant principle: an inductive invariant contains every reachable state.
  invariant : ∀ {I : Pred} → Init ⊆ I → (∀ {s s′} → I s → Step s s′ → I s′) → Reach ⊆ I
  invariant {I} init⊆I preserve = Reach-least FI⊆I
    where
      FI⊆I : F I ⊆ I
      FI⊆I (inj₁ i)              = init⊆I i
      FI⊆I (inj₂ (_ , is , st))  = preserve is st
```

Como exemplo, considere um contador que começa em 0 e soma 2 a cada passo. Seus estados
alcançáveis são todos pares, e a prova consiste em verificar as duas condições de um invariante
indutivo:

```haskell
-- Example: a counter that starts at 0 and adds 2 at each step.
module Counter where
  open import Data.Nat using (ℕ; zero; suc)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl)

  data Even : ℕ → Set where
    even-zero : Even zero
    even-ss   : ∀ {n} → Even n → Even (suc (suc n))

  Init : ℕ → Set
  Init n = n ≡ 0

  Step : ℕ → ℕ → Set
  Step n m = m ≡ suc (suc n)

  -- The initial state is even ...
  init-even : ∀ {n} → Init n → Even n
  init-even refl = even-zero

  -- ... and a step preserves evenness.
  step-even : ∀ {n m} → Even n → Step n m → Even m
  step-even e refl = even-ss e

  only-even : ∀ {n} → Reach Init Step n → Even n
  only-even = invariant Init Step {I = Even} init-even step-even
```

O mesmo padrão — definir um operador monótono, tomar seu menor ponto fixo, raciocinar por indução
de Park — está por trás das semânticas operacionais dadas por regras de inferência, da semântica de
laços, das análises de fluxo de dados e da interpretação abstrata (Cousot e Cousot), e dos sistemas
de tipos definidos por regras de tipagem.

## Parte II — O teorema do ponto fixo de Banach

### Espaços métricos e contrações

Um **espaço métrico** $$(X, d)$$ é um conjunto com uma distância
$$d : X \times X \to \mathbb{R}_{\ge 0}$$ tal que $$d(x, y) = 0$$ exatamente quando $$x = y$$,
$$d(x, y) = d(y, x)$$, e vale a desigualdade triangular $$d(x, z) \le d(x, y) + d(y, z)$$. Uma
sequência $$(x_n)$$ é uma **sequência de Cauchy** quando seus termos ficam arbitrariamente
próximos uns dos outros: para todo $$\varepsilon > 0$$ existe $$N$$ tal que
$$d(x_m, x_n) < \varepsilon$$ para todos $$m, n \ge N$$. O espaço é **completo** quando toda
sequência de Cauchy converge. Os números reais são completos; os racionais não.

Uma função $$f : X \to X$$ é uma **contração** quando existe uma constante $$0 \le q < 1$$ tal que

$$
d(f(x), f(y)) \le q \, d(x, y) \quad \text{para todos } x, y \in X.
$$

Uma contração aproxima qualquer par de pontos por pelo menos o fator $$q$$.

### O teorema e sua demonstração

> **Teorema (Banach, 1922).** Seja $$(X, d)$$ um espaço métrico completo não vazio e
> $$f : X \to X$$ uma contração com constante $$q$$. Então $$f$$ tem **exatamente um** ponto fixo
> $$x^*$$. Além disso, para qualquer ponto inicial $$x_0$$, a sequência $$x_{n+1} = f(x_n)$$
> converge para $$x^*$$, e
> $$d(x_n, x^*) \le \dfrac{q^n}{1 - q}\, d(x_0, x_1)$$.

_Demonstração._ Fixe $$x_0 \in X$$ (o espaço é não vazio) e seja $$x_{n+1} = f(x_n)$$. Por
indução em $$n$$, usando a propriedade de contração,
$$d(x_{n+1}, x_n) \le q^n \, d(x_1, x_0)$$. Então, pela desigualdade triangular e pela soma de uma
série geométrica,

$$
d(x_n, x_{n+k}) \le \sum_{j=n}^{n+k-1} d(x_j, x_{j+1}) \le \sum_{j=n}^{\infty} q^j \, d(x_0, x_1)
= \frac{q^n}{1 - q}\, d(x_0, x_1).
$$

Como $$q^n \to 0$$, a sequência é de Cauchy e, pela completude, converge para algum $$x^*$$. Uma
contração é contínua; logo, $$f(x^*) = f(\lim x_n) = \lim x_{n+1} = x^*$$: o limite é um ponto
fixo. Se $$y^*$$ é outro ponto fixo, então
$$d(x^*, y^*) = d(f(x^*), f(y^*)) \le q \, d(x^*, y^*)$$ e, como $$q < 1$$, isso força
$$d(x^*, y^*) = 0$$, isto é, $$x^* = y^*$$. Por fim, fazendo $$k \to \infty$$ na estimativa acima,
obtemos a cota de erro. $$\square$$

Em comparação com Knaster–Tarski, o teorema de Banach dá mais e exige mais. Ele requer uma
estrutura métrica e uma hipótese forte sobre $$f$$, mas fornece _unicidade_, um _algoritmo_ (iterar
$$f$$ a partir de qualquer ponto) e uma _taxa de convergência_.

Um exemplo clássico: a equação $$x = \cos x$$ tem exatamente uma solução em $$[0, 1]$$. O cosseno
leva $$[0, 1]$$ em $$[\cos 1, 1] \subseteq [0, 1]$$ e, pelo teorema do valor médio,
$$\lvert \cos x - \cos y \rvert \le \operatorname{sen}(1) \lvert x - y \rvert$$ nesse intervalo,
com $$\operatorname{sen} 1 \approx 0{,}84 < 1$$. Iterar o cosseno a partir de qualquer ponto do
intervalo (aperte repetidamente a tecla `cos` de uma calculadora, em radianos) converge para
$$x^* \approx 0{,}739085$$. O mesmo argumento, aplicado a um operador integral, prova o teorema de
Picard–Lindelöf sobre existência e unicidade de soluções de equações diferenciais ordinárias; e,
na ciência da computação, o operador de Bellman de um processo de decisão de Markov com fator de
desconto $$\gamma < 1$$ é uma $$\gamma$$-contração, e é por isso que a iteração de valores converge.

### Formalização em Agda: o espaço das streams

Formalizar o teorema de Banach para os números reais exige uma teoria substancial de análise real,
que a biblioteca padrão de Agda não oferece. Felizmente, o teorema tem uma instância muito natural
na ciência da computação, em que tudo pode ser enunciado com números naturais.

Considere **streams** (sequências infinitas) sobre um conjunto $$A$$, representadas como funções de
posições em elementos. A distância entre duas streams é $$d(xs, ys) = 2^{-n}$$, em que $$n$$ é a
primeira posição em que elas diferem (e $$0$$ quando são iguais): streams estão próximas quando
concordam num prefixo longo. Esse é um espaço métrico completo — na verdade, um espaço
_ultramétrico_, em que $$d(x, z) \le \max(d(x, y), d(y, z))$$. Em vez de calcular distâncias,
trabalhamos com a relação "concordam nas primeiras $$n$$ posições", que diz exatamente que
$$d(xs, ys) \le 2^{-n}$$:

```haskell
-- Streams as functions from positions to elements.
Stream : Set → Set
Stream A = ℕ → A

module _ {A : Set} where

  -- xs ≈[ n ] ys: the streams agree on the first n positions,
  -- i.e. their distance is at most 2⁻ⁿ.
  _≈[_]_ : Stream A → ℕ → Stream A → Set
  xs ≈[ n ] ys = ∀ i → i < n → xs i ≡ ys i

  -- Every two streams are at distance at most 2⁰ = 1.
  ≈-zero : ∀ {xs ys} → xs ≈[ 0 ] ys
  ≈-zero i ()
```

Uma contração com constante $$\tfrac{1}{2}$$ é então uma função que _ganha uma posição de
concordância_: se as entradas concordam até $$n$$, as saídas concordam até $$n + 1$$.

```haskell
  -- f is a contraction with constant 1/2: it gains one position of agreement.
  Contractive : (Stream A → Stream A) → Set
  Contractive f = ∀ {n xs ys} → xs ≈[ n ] ys → f xs ≈[ suc n ] f ys
```

A prova segue o argumento de Banach passo a passo. A iteração começa de uma stream constante — é
aqui que a hipótese de o espaço ser não vazio é necessária, na forma de um elemento `a₀ : A`. A
estimativa $$d(x_n, x_{n+k}) \le q^n d(x_0, x_1)/(1-q)$$ vira o enunciado de que `iter n` e
`iter (n + k)` concordam até $$n$$, provado por uma indução simples:

```haskell
  module Banach (f : Stream A → Stream A) (contr : Contractive f) (a₀ : A) where

    -- The Picard iteration, starting from the constant stream a₀.
    iter : ℕ → Stream A
    iter zero    = λ _ → a₀
    iter (suc n) = f (iter n)

    -- The iterates form a Cauchy sequence: iter n and iter (n + k) agree up to n.
    cauchy : ∀ n k → iter n ≈[ n ] iter (n + k)
    cauchy zero    k = ≈-zero
    cauchy (suc n) k = contr (cauchy n k)
```

Nesse espaço, a completude tem uma forma concreta: o limite da sequência de Cauchy pode ser lido
posição por posição, porque a posição `i` não muda mais depois da iteração `i + 1`. Em seguida,
provamos que o limite está próximo de cada iterado:

```haskell
    -- The limit: position i is already stable at iteration i + 1.
    fix : Stream A
    fix i = iter (suc i) i

    -- The limit agrees with iter n on the first n positions.
    fix≈iter : ∀ n → fix ≈[ n ] iter n
    fix≈iter n i i<n =
      subst (λ m → iter (suc i) i ≡ iter m i)
            (m+[n∸m]≡n i<n)
            (cauchy (suc i) (n ∸ suc i) i (n<1+n i))
```

Existência e unicidade seguem a demonstração no papel. Para a existência, `fix` concorda com
`iter i` até `i`; logo, `f fix` concorda com `f (iter i) = iter (suc i)` até `i + 1`, e na posição
`i` isso é `fix i` por definição. Para a unicidade, o argumento "$$d(x^*, y^*) \le q\, d(x^*, y^*)$$
implica $$d(x^*, y^*) = 0$$" vira uma indução que mostra que dois pontos fixos concordam nas
primeiras $$n$$ posições, para todo $$n$$:

```haskell
    -- Existence: fix is a fixed point of f.
    fixed : ∀ i → f fix i ≡ fix i
    fixed i = contr (fix≈iter i) i (n<1+n i)

    -- Uniqueness: every fixed point of f is equal to fix.
    unique : ∀ (ys : Stream A) → (∀ i → f ys i ≡ ys i) → ∀ i → ys i ≡ fix i
    unique ys ys-fixed i = agree (suc i) i (n<1+n i)
      where
        agree : ∀ n → ys ≈[ n ] fix
        agree zero    = ≈-zero
        agree (suc n) j j<1+n =
          trans (sym (ys-fixed j)) (trans (contr (agree n) j j<1+n) (fixed j))
```

### Aplicação: definições guardadas e o princípio do ponto fixo único

Equações entre streams são uma forma comum de defini-las. Por exemplo,

$$
xs = 1 :: \mathit{map}\,(2 \times)\, xs
$$

define a stream $$1, 2, 4, 8, \ldots$$ O lado direito é uma função de $$xs$$, e a equação pede um
ponto fixo dela. Por que essa equação tem solução — e apenas uma? A função produz o primeiro
elemento (`1`) _antes_ de olhar para o seu argumento: ela é **guardada**. Em consequência, se duas
entradas concordam em $$n$$ posições, as saídas concordam em $$n + 1$$: funções guardadas são
contrações da métrica das streams. O teorema de Banach diz, então, que toda equação guardada define
uma única stream.

A unicidade também dá um princípio de prova conveniente: **para mostrar que uma stream é igual à
solução de uma equação guardada, mostre que ela satisfaz a mesma equação.** Em Agda:

```haskell
-- Example: the stream defined by  xs = 1 ∷ map (2 *_) xs.
module PowersOfTwo where

  step : Stream ℕ → Stream ℕ
  step xs zero    = 1
  step xs (suc i) = 2 * xs i

  -- step is a guarded definition, hence a contraction.
  step-contr : Contractive step
  step-contr h zero    _       = refl
  step-contr h (suc i) (s≤s i<n) = cong (2 *_) (h i i<n)

  open Banach step step-contr 0

  -- The powers of two are also a fixed point of step ...
  pow-fixed : ∀ i → step (2 ^_) i ≡ 2 ^ i
  pow-fixed zero    = refl
  pow-fixed (suc i) = refl

  -- ... so, by uniqueness, they are the stream defined by the equation.
  fix≡pow : ∀ i → fix i ≡ 2 ^ i
  fix≡pow i = sym (unique (2 ^_) pow-fixed i)
```

A prova de que `fix` é a stream das potências de dois não exigiu nenhuma indução sobre as posições:
bastou verificar que $$i \mapsto 2^i$$ satisfaz a equação que define a stream, o que vale por
computação. Sem a guarda, a unicidade falha: toda stream é ponto fixo da função identidade, que não
é uma contração.

Essa conexão entre recursão guardada e contrações é a base da semântica métrica de tipos e
processos recursivos, e da modalidade _later_ de Nakano e da teoria de tipos guardada, que tornam o
raciocínio "um passo a mais de concordância" disponível diretamente no sistema de tipos.

## Conclusão

Os dois teoremas são duas respostas para a mesma pergunta — _quando $$x = f(x)$$ tem solução?_ —,
e cada um traz seu próprio princípio de prova:

|                    | Knaster–Tarski              | Banach                             |
| ------------------ | --------------------------- | ---------------------------------- |
| Estrutura          | reticulado completo         | espaço métrico completo não vazio  |
| Hipótese           | $$f$$ monótona              | $$f$$ uma contração                |
| Conclusão          | menor e maior ponto fixo    | ponto fixo único                   |
| Construção         | ínfimo dos pontos pré-fixos | limite dos iterados                |
| Princípio de prova | indução de Park             | unicidade das soluções             |
| Em Agda            | tipos indutivos             | definições guardadas (contrativas) |

As formalizações também mostraram algo que as demonstrações no papel escondem: o reticulado dos
subconjuntos exige impredicatividade, e essa é uma das razões pelas quais assistentes de provas como
Agda tomam os tipos indutivos como primitivos, em vez de defini-los como menores pontos fixos.

## Referências

- B. Knaster. _Un théorème sur les fonctions d'ensembles_. Annales de la Société Polonaise de
  Mathématique 6, 1928.
- A. Tarski. _A lattice-theoretical fixpoint theorem and its applications_. Pacific Journal of
  Mathematics 5(2), 1955.
- S. Banach. _Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales_. Fundamenta Mathematicae 3, 1922.
- P. Cousot e R. Cousot. _Constructive versions of Tarski's fixed point theorems_. Pacific
  Journal of Mathematics 82(1), 1979.
- B. A. Davey e H. A. Priestley. _Introduction to Lattices and Order_. 2ª edição, Cambridge
  University Press, 2002.
- H. Nakano. _A modality for recursion_. LICS, 2000.
- L. Birkedal, R. E. Møgelberg, J. Schwinghammer e K. Støvring. _First steps in synthetic
  guarded domain theory: step-indexing in the topos of trees_. Logical Methods in Computer
  Science 8(4), 2012.
