---
layout: post
lang: pt-BR
alt_url: /blog/2027/reals-as-cauchy-sequences/
permalink: /pt/blog/2027/reais-como-sequencias-de-cauchy/
title: "Construindo os conjuntos numéricos em Agda, parte 4: os reais como sequências de Cauchy"
description: "Uma segunda construção dos números reais, como sequências de Cauchy de racionais no estilo de Bishop: totalmente construtiva, verificada com --safe, e isomorfa aos reais de Dedekind quando se admite o terceiro excluído."
date: 2027-01-26
tags: [Agda, formalização, conjuntos numéricos, números reais, matemática construtiva]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

O [post anterior](/pt/blog/2027/construcao-dos-reais/) construiu os números reais como cortes de
Dedekind, seguindo o capítulo 5 do livro _A Construção dos Números_, de Jamil Ferreira. Aquela
construção precisou da lógica clássica em vários pontos: para provar que a ordem é total, para
formar supremos, para escolher dígitos decimais. Este post vai além do livro e apresenta a outra
construção clássica de ℝ, devida a Cantor e Méray: um número real é uma **sequência de Cauchy de
racionais**.

Seguimos a versão de Errett Bishop, de _Foundations of Constructive Analysis_ (1967), que tem uma
propriedade notável: ela funciona **sem o terceiro excluído**. Todo o módulo é verificado com a
opção `--safe` do Agda, que proíbe postulados. Na última seção comparamos as duas construções e
mostramos que, classicamente, elas dão os mesmos números reais.

Como nos posts anteriores, todo o código foi copiado literalmente da formalização (Agda 2.7.0.1,
biblioteca padrão 2.2), disponível, com um `flake.nix`, na pasta
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
do repositório deste site, nos arquivos `CauchyReals.agda` e `CauchyDedekind.agda`.

## Sequências regulares

A definição usual diz que uma sequência $$(x_n)$$ de racionais é de Cauchy quando, para todo
$$\varepsilon > 0$$, existe $$N$$ tal que $$|x_m - x_n| < \varepsilon$$ para todos
$$m, n \ge N$$. Construtivamente, uma afirmação de existência precisa vir com uma forma de
encontrar a testemunha, então uma sequência de Cauchy teria de carregar uma função
$$\varepsilon \mapsto N$$: um _módulo de convergência_. A ideia de Bishop é fixar o módulo de uma
vez por todas. Um número real é uma sequência **regular**, cujo $$n$$-ésimo termo está a no máximo
$$1/(n+1)$$ do limite:

$$
|x_m - x_n| \le \frac{1}{m+1} + \frac{1}{n+1} \quad \text{para todos } m, n.
$$

Em Agda, um número real é um registro com a sequência e a prova de regularidade:

```haskell
-- A real number is a regular sequence of rationals: its n-th term
-- approximates it with an error of at most 1/(n+1).
record ℝ : Set where
  constructor mkℝ
  field
    seq : ℕ → ℚ
    reg : ∀ m n → ∣ seq m -q seq n ∣ ≤q 1/suc m +q 1/suc n
open ℝ public
```

em que `1/suc n` é o racional $$1/(n+1)$$. Observe que esse tipo vive em `Set`: uma sequência é uma
função de ℕ em ℚ, um objeto "pequeno", enquanto um corte de Dedekind é um predicado sobre ℚ e vive
em `Set₁`. Os problemas de tamanho do post anterior, que precisaram do terceiro excluído como forma
de redimensionamento proposicional, não aparecem aqui.

Sequências diferentes podem representar o mesmo real: $$1, 1, 1, \ldots$$ e
$$1 + \tfrac{1}{2}, 1 + \tfrac{1}{3}, \ldots$$, por exemplo. Duas sequências regulares são iguais
quando seus termos estão a no máximo a soma de seus erros:

```haskell
-- Two reals are equal when their n-th terms are within 2/(n+1).
infix 4 _≃_

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≃-bound : ∀ n → ∣ seq x n -q seq y n ∣ ≤q 1/suc n +q 1/suc n
open _≃_ public
```

Reflexividade e simetria são imediatas; a transitividade não. De $$x \simeq y$$ e $$y \simeq z$$
obtemos apenas $$|x_n - z_n| \le 4/(n+1)$$, o dobro do necessário. O truque (Lema 2.3 de Bishop) é
passar por um índice $$m$$ distante, em que as três sequências estão muito próximas, e usar a
propriedade arquimediana de ℚ para eliminar o erro extra: se uma cota vale a menos de um racional
arbitrariamente pequeno, ela vale exatamente.

Os racionais são as sequências constantes:

```haskell
-- A rational is the constant sequence.
ι : ℚ → ℝ
seq (ι q) _   = q
reg (ι q) m n = ∼⇒∣-∣≤ (∼-refl (sum-nonneg m n))
```

## Adição: amostrando mais adiante

Somar termo a termo não funciona bem: $$x_n + y_n$$ tem erro $$2/(n+1)$$, e não $$1/(n+1)$$. A
solução é amostrar as parcelas mais adiante, onde elas são duas vezes mais precisas:

```haskell
-- Bishop's sum: (x + y) n = x (2n+1) + y (2n+1).  Sampling at 2n + 1
-- halves the errors, so that the sum is again regular.
```

```haskell
_+_ : ℝ → ℝ → ℝ
seq (x + y) n   = seq x (odd n) +q seq y (odd n)
reg (x + y) m n = ∼⇒∣-∣≤ (+-reg x y m n)

-_ : ℝ → ℝ
seq (- x) n   = -q seq x n
reg (- x) m n = ∼⇒∣-∣≤ (∼-neg (reg∼ x m n))
```

As definições usam **copadrões** (_copatterns_): um real é definido dando separadamente sua
sequência (`seq`) e sua prova de regularidade (`reg`). As leis de grupo abeliano decorrem das leis
correspondentes de ℚ, mais um pouco de contabilidade dos erros.

## A ordem, construtivamente

Quando um real é positivo? Não quando ele "não é ≤ 0": isso seria uma negação, sem informação.
Construtivamente, $$x > 0$$ precisa vir com uma **evidência**: um índice em que a aproximação está
acima do próprio erro, de modo que todos os termos seguintes ficam longe de zero.

```haskell
-- x is positive when some approximation is above its own error bound:
-- x n > 1/(n+1) for some n.  This is a *witness*, not a mere negation.
record Pos (x : ℝ) : Set where
  constructor pos
  field
    index : ℕ
    above : 1/suc index <q seq x index
open Pos public

-- x is non-negative when no approximation is below minus its error.
record NonNeg (x : ℝ) : Set where
  constructor nonneg
  field
    ≥-bound : ∀ n → -q (1/suc n) ≤q seq x n
open NonNeg public

infix 4 _<_ _≤_ _>_ _≥_

record _<_ (x y : ℝ) : Set where
  constructor <ʳ
  field
    pos-diff : Pos (y - x)
open _<_ public

record _≤_ (x y : ℝ) : Set where
  constructor ≤ʳ
  field
    nonneg-diff : NonNeg (y - x)
open _≤_ public
```

Aqui o contraste com o post anterior é mais nítido. Para cortes de Dedekind a ordem era total,
$$x \le y$$ ou $$y \le x$$, provado com o terceiro excluído. Para sequências de Cauchy a
totalidade **não é demonstrável**: para decidir se $$x \le 0$$ ou $$0 \le x$$ poderíamos precisar
inspecionar infinitos termos. Para uma sequência binária $$b$$, seja $$x$$ igual a $$0$$ se $$b$$
não contém nenhum $$1$$, e $$(-1)^k/(k+1)$$ se seu primeiro $$1$$ está na posição $$k$$; essa é uma
sequência regular, computável a partir de $$b$$. Saber que $$x \le 0$$ ou $$0 \le x$$ nos diria,
para toda $$b$$, que seu primeiro $$1$$ (se houver) não está numa posição par, ou não está numa
posição ímpar. Esse é um princípio de onisciência (LLPO) que não é demonstrável construtivamente.
O que resta é um princípio mais fraco, mas muito útil:

```haskell
-- 5.3 Approximate splitting
--
-- Classically, the order of ℝ is total (Chapter 5 proves  x ≤ y ⊎ y ≤ x
-- with the law of excluded middle).  Constructively this is not
-- provable: deciding  x ≤ 0 ⊎ 0 ≤ x  for a real given by its sequence
-- would require inspecting infinitely many terms.  (Totality implies
-- the "lesser limited principle of omniscience" (LLPO) for sequences of
-- bits, which is not constructively provable.)
--
-- What *is* provable is cotransitivity: if x < y, then any z is either
-- above x or below y.  Since x < y is witnessed by a positive gap, one
-- finite approximation of z, compared (decidably!) with rationals, tells
-- which alternative holds; the two may well both be true.

cotransitive : ∀ {x y} → x < y → ∀ z → x < z ⊎ z < y
```

Se $$x < y$$, a folga entre eles é um racional positivo, e comparar **uma** aproximação racional
de $$z$$ com racionais (o que _é_ decidível) nos diz de que lado da folga $$z$$ está.

## Multiplicação

O produto tem a mesma dificuldade da soma, agravada: o erro de $$x_n \cdot y_n$$ depende dos
**tamanhos** de $$x$$ e $$y$$. Todo real tem uma cota, calculada apenas a partir do seu primeiro
termo:

```haskell
-- Every term of x is within 1/(n+1) + 1 ≤ 2 of x 0, so the natural
-- number K x above ∣ x 0 ∣ + 2 (Bishop's K_x) bounds all of them.  It is
-- computed from the first term alone.
-- (Opaque, so that the type checker never computes with it.)
opaque
  K : ℝ → ℕ
  K x = proj₁ (Q.archimedean (∣ seq x 0 ∣ +q (1ℚ +q 1ℚ)))

  K-bound : ∀ x n → ∣ seq x n ∣ ≤q ↑ (⁺ K x)
```

e os fatores são amostrados num índice grande o bastante para compensar as cotas de ambos:

```haskell
-- The factors of the n-th term of x · y are sampled at the index
--   2k(n + 1) − 1,
-- whose error 1/(2k(n+1)) is the error 1/(n+1) divided by 2k.  (This is
-- Bishop's index 2kn, shifted to start at 0.)
mul-index : ℝ → ℝ → ℕ → ℕ
mul-index x y n = scale (odd (K x N.+ K y)) n
```

```haskell
-- Bishop's product:  (x · y) n = x i · y i,  with i = 2k(n+1) − 1.
infixl 7 _*_

_*_ : ℝ → ℝ → ℝ
seq (x * y) n   = seq x (mul-index x y n) *q seq y (mul-index x y n)
reg (x * y) m n = ∼⇒∣-∣≤ (∼-cong Q.≈-refl (Q.+-cong (2k-index x y m) (2k-index x y n)) Q.≈-refl
                                (mul-raw x y (mul-index x y m) (mul-index x y n)))
```

Provar as leis de anel diretamente seria penoso: em $$(xy)z$$ e $$x(yz)$$ os fatores são amostrados
em índices diferentes, que dependem das cotas de reais diferentes. A formalização prova, em vez
disso, uma única ferramenta: uma sequência racional $$p$$ _aproxima_ $$x$$ se os termos de $$x$$
estão próximos dos $$p_m$$, com um erro que tende a zero; dois reais aproximados pela mesma
sequência são iguais; e as aproximações são compatíveis com as operações.

```haskell
-- A rational sequence p approximates x when the n-th term of x is close
-- to p m, up to 1/(n+1) plus a constant multiple of 1/(m+1), for all n
-- and m; p must also be bounded.  Two reals approximated by the same
-- sequence are equal, and approximations are compatible with the
-- operations.  (This is a uniform version of Bishop's Lemma 2.3.)

record Approx (x : ℝ) (p : ℕ → ℚ) : Set where
  constructor approx
  field
    rate       : ℚ
    near       : ∀ n m → seq x n ∼[ 1/suc n +q rate *q 1/suc m ] p m
    size       : ℚ
    size-bound : ∀ m → ∣ p m ∣ ≤q size
open Approx public
```

Com ela, cada lei de anel cabe numa linha, reduzida à mesma lei em ℚ:

```haskell
*-assoc : ∀ x y z → (x * y) * z ≃ x * (y * z)
*-assoc x y z = approx-≃ (approx-* (x * y) z (approx-* x y (ax x) (ax y)) (ax z))
                         (approx-* x (y * z) (ax x) (approx-* y z (ax y) (ax z)))
                         (λ m → Q.*-assoc (seq x m) (seq y m) (seq z m))
```

O resultado, `ℝ-commutativeRing`, é um anel comutativo no sentido da biblioteca padrão do Agda.

## Inversos e afastamento

Um real positivo tem inverso: a partir de algum índice seus termos estão acima de um racional
positivo $$c$$, e então $$1/x_i$$ é regular se o índice $$i$$ for escolhido grande o bastante, pois
$$|1/a - 1/b| \le |a - b|/c^2$$:

```haskell
-- Bishop's Lemma 2.9, adapted.  Let x m ≥ c > 0 for all m ≥ N (a
-- PosBound), and let L be a natural number above 1/c².  The inverse of
-- x is the sequence
--     (x⁻¹) n = 1 / x i,   with  i = (L + 1)(n + 1) − 1 + N,
-- regular because  ∣ 1/x i − 1/x j ∣ ≤ ∣ x i − x j ∣ / c².
module Inverse (x : ℝ) (b : PosBound x) where
```

Quais reais são invertíveis? Classicamente, os diferentes de zero. Construtivamente, "diferente" é
uma noção fraca: $$\lnot(x \simeq 0)$$ diz apenas que $$x = 0$$ leva a uma contradição, e não dá
nenhum índice em que $$x$$ esteja visivelmente longe de zero. A noção útil é o **afastamento**
(_apartness_):

```haskell
-- Apartness: x # y when x and y are separated by a positive gap.  This,
-- not ¬ (x ≃ y), is the constructive notion of being different.
infix 4 _#_

_#_ : ℝ → ℝ → Set
x # y = x < y ⊎ y < x
```

e um real afastado de zero tem inverso:

```haskell
inverse-of : (x : ℝ) → x # 0ℝ → Σ[ y ∈ ℝ ] (x * y ≃ 1ℝ)
```

Portanto esses reais não são um corpo ordenado no sentido do segundo post. A formalização explica
exatamente por quê:

```haskell
-- 8. Why ℝ is not shown to be an ordered field
--
-- Chapter 4 defines an ordered field (IsOrderedField) by two demands
-- that are not constructively provable for these reals:
--
--   * ≤-totalᶠ : ∀ x y → x ≤ y ⊎ y ≤ x.  Deciding x ≤ 0 ⊎ 0 ≤ x for a
--     regular sequence would require inspecting infinitely many terms
--     (see the comment on approximate splitting in Part I, 5.3); in
--     its place we have cotransitivity,  x < y → x < z ⊎ z < y.
--
--   * *-inverseᶠ : ∀ x → ¬ (x ≃ 0) → ∃[ y ] (x * y ≃ 1).  To invert x
--     we must find an n with ∣ x n ∣ > 1/(n+1), and ¬ (x ≃ 0) only says
--     that such an n cannot fail to exist.  Turning this double negation
--     into an actual n is Markov's principle, which is not provable in
--     Agda without postulates.
--
-- The constructive replacement is a *Heyting field*: a commutative ring
-- (ℝ-commutativeRing) with an apartness relation _#_ such that 0 # 1
-- and every x # 0 is invertible (inv, *-inverseʳ).  Apartness implies
-- inequality (#⇒≄), but not conversely.  With excluded middle both
-- missing properties follow, and Chapter 5 shows that the Dedekind reals
-- then form an ordered field.
```

## Completude

Para cortes de Dedekind, completude era a propriedade do supremo. Para sequências de Cauchy ela não
é demonstrável construtivamente (o supremo de uma sequência binária nos diria se a sequência
contém um $$1$$). O que vale é a **completude de Cauchy**: toda sequência de Cauchy de números
_reais_ converge. Primeiro precisamos de uma noção de distância entre reais; ela é enunciada sobre
as sequências aproximantes e provada equivalente à formulação pela ordem,
$$-\varepsilon \le x - y \le \varepsilon$$:

```haskell
record _≈[_]_ (x : ℝ) (ε : ℚ) (y : ℝ) : Set where
  constructor within
  field
    near-bound : ∀ n → seq x n ∼[ ε +q (1/suc n +q 1/suc n) ] seq y n
open _≈[_]_ public

_≈ᵒ[_]_ : ℝ → ℚ → ℝ → Set
x ≈ᵒ[ ε ] y = (- ι ε ≤ x - y) × (x - y ≤ ι ε)
```

Um primeiro resultado, tranquilizador: um real é o limite das suas próprias aproximações. É o que
a definição prometia: o $$n$$-ésimo termo está a no máximo $$1/(n+1)$$ do número real.

```haskell
-- Bishop's estimate  ∣ x − x n ∣ ≤ 1/(n+1).  A real number is within
-- 1/(n+1) of (the embedding of) its own n-th approximation; this is what
-- "the regular sequence x converges to the real number x" means.

approximation : ∀ x n → x ≈[ 1/suc n ] ι (seq x n)
```

Uma sequência de Cauchy de reais vem com o seu módulo, como discutido no início:

```haskell
-- A sequence of reals converges to ℓ when, for every precision 1/(k+1),
-- its terms are eventually that close to ℓ.
ConvergesTo : (ℕ → ℝ) → ℝ → Set
ConvergesTo a ℓ = ∀ k → ∃[ N ] (∀ n → N N.≤ n → a n ≈[ 1/suc k ] ℓ)
```

```haskell
-- A Cauchy sequence comes with a modulus: from index modulus k on, any
-- two terms are within 1/(k+1).
record CauchySeq : Set where
  field
    term    : ℕ → ℝ
    modulus : ℕ → ℕ
    cauchy  : ∀ k m n → modulus k N.≤ m → modulus k N.≤ n → term m ≈[ 1/suc k ] term n
open CauchySeq public
```

O limite é construído por um argumento **diagonal**: tomamos os termos da sequência em índices
crescentes dados pelo módulo e, do $$n$$-ésimo desses reais, tomamos sua $$(2n+1)$$-ésima
aproximação racional:

```haskell
-- 5. Completeness
--
-- The limit is built by a diagonal argument.  Let idx be a non-decreasing
-- sequence of indices with idx n ≥ modulus (2n+1), so that the reals
-- a n = term (idx n) satisfy  a m ≈[ 1/(2m+2) ] a n  for m ≤ n.  The limit
-- is the sequence of rationals
--
--     ℓ n = (a n) (2n+1),
--
-- the (2n+1)-th approximation of the n-th selected term.  Both errors are
-- then at most 1/(2n+2), which makes ℓ regular.
```

```haskell
-- The limit.
lim : ℝ
seq lim n   = seq (stage n) (odd n)
reg lim m n = lim-reg m n (N.≤-total m n)
```

```haskell
completeness : (s : CauchySeq) → Σ[ ℓ ∈ ℝ ] ConvergesTo (term s) ℓ
completeness s = Limit.lim s , Limit.lim-converges s
```

A mesma parte do arquivo prova que ℚ é denso em ℝ e que ℝ é arquimediano. Nenhum princípio de
escolha é usado: o módulo faz parte dos dados, de modo que a construção do limite é uma função
comum.

## Reais de Cauchy e reais de Dedekind

Como as duas construções se relacionam? De um real de Cauchy $$x$$ obtemos um corte de Dedekind:
os racionais que estão abaixo de algum dos intervalos
$$[x_n - \tfrac{1}{n+1}, x_n + \tfrac{1}{n+1}]$$ que contêm $$x$$.

```haskell
record Below (x : C.ℝ) (p : ℚ) : Set where
  constructor below
  field
    index : ℕ
    under : p <q seq x index -q 1/suc index
open Below public
```

```haskell
-- The cut of a Cauchy real.  All six properties are proved
-- constructively: no excluded middle is used.
toCut : C.ℝ → D.ℝ
toCut x = record
  { L         = Below x
  ; L-resp    = λ { p≈q (below n lt) → below n (Q.<-resp-≈ p≈q Q.≈-refl lt) }
  ; inhabited = (seq x zero -q 1/suc zero) -q 1ℚ , below zero (Q.below (seq x zero -q 1/suc zero))
  ; bounded   = seq x zero +q 1/suc zero , above-∉ x zero
  ; down      = λ { (below n lt) p<q → below n (Q.<-trans p<q lt) }
  ; rounded   = λ { {p} (below n lt) →
                    Q.mid p (seq x n -q 1/suc n) , proj₁ (Q.density lt) , below n (proj₂ (Q.density lt)) }
  }
```

Essa direção é construtiva: a pertinência ao corte é uma proposição que pode ser escrita sem
decidir nada. A aplicação preserva e reflete a ordem, preserva os racionais e a adição, e é
injetiva.

A volta precisa _produzir_ uma sequência a partir de um corte: para cada $$n$$, um racional
$$a_n$$ no corte com $$a_n + 1/(n+1)$$ fora dele. Um corte só nos diz quais racionais pertencem a
ele, não como encontrar um perto da sua fronteira. A formalização usa a função `approx` do post
anterior, que encontra esse elemento com o terceiro excluído:

```haskell
-- 5. From cuts to Cauchy sequences
--
-- This direction is classical: Chapter 5's `approx` finds, for every
-- rational w > 0, an element a of the cut with a + w outside it, and it
-- does so with excluded middle.  With w = 1/(n+1) we get the n-th term
-- of a regular sequence.
------------------------------------------------------------------------

-- (Opaque, so that the type checker never unfolds the classical search.)
opaque
  approximant : D.ℝ → ℕ → ℚ
  approximant c n = proj₁ (D.approx c (1/suc-pos n))

  approximant-∈ : ∀ c n → D.L c (approximant c n)
  approximant-∈ c n = proj₁ (proj₂ (D.approx c (1/suc-pos n)))

  approximant-∉ : ∀ c n → ¬ D.L c (approximant c n +q 1/suc n)
  approximant-∉ c n = proj₂ (proj₂ (D.approx c (1/suc-pos n)))
```

```haskell
-- The approximants form a regular sequence.
fromCut : D.ℝ → C.ℝ
seq (fromCut c) n   = approximant c n
reg (fromCut c) m n = C.∼⇒∣-∣≤ (close (widenˡ (approximant-< c m n) (1/suc-nonneg m))
                                      (widenʳ (approximant-< c n m) (1/suc-nonneg n)))
```

Juntando tudo, as duas construções são isomorfas, como estruturas ordenadas com adição:

```haskell
record Isomorphism : Set₁ where
  field
    to           : C.ℝ → D.ℝ
    from         : D.ℝ → C.ℝ
    to-cong      : ∀ {x y} → x C.≃ y → to x D.≃ to y
    from-cong    : ∀ {c d} → c D.≃ d → from c C.≃ from d
    to-from      : ∀ c → to (from c) D.≃ c
    from-to      : ∀ x → from (to x) C.≃ x
    to-ι         : ∀ q → to (C.ι q) D.≃ D.ι q
    to-+         : ∀ x y → to (x C.+ y) D.≃ to x D.+ to y
    to-neg       : ∀ x → to (C.- x) D.≃ D.- to x
    to-mono-≤    : ∀ {x y} → x C.≤ y → to x D.≤ to y
    to-reflects-≤ : ∀ {x y} → to x D.≤ to y → x C.≤ y
    to-mono-<    : ∀ {x y} → x C.< y → to x D.< to y
    to-reflects-< : ∀ {x y} → to x D.< to y → x C.< y

cauchy≅dedekind : Isomorphism
```

Classicamente, então, há uma única reta real, e a escolha entre cortes e sequências é questão de
conveniência. Construtivamente, sem escolha enumerável, os reais de Cauchy podem ser apenas uma
parte dos reais de Dedekind: as duas construções diferem exatamente no passo que a formalização
marca como clássico.

## Comparando as duas construções

|              | Cortes de Dedekind (capítulo 5)   | Sequências de Cauchy (Bishop)             |
| ------------ | --------------------------------- | ----------------------------------------- |
| Um real é    | um conjunto de racionais (`Set₁`) | uma função ℕ → ℚ (`Set`)                  |
| Lógica       | terceiro excluído                 | construtiva, `--safe`                     |
| Ordem        | total                             | cotransitiva, com afastamento             |
| Inverso de   | todo $$x \ne 0$$                  | todo $$x \mathrel{\#} 0$$                 |
| Completude   | supremos                          | sequências de Cauchy com módulo convergem |
| Aproximações | obtidas com o terceiro excluído   | fazem parte dos dados                     |

A última linha merece um comentário. Um real de Cauchy é, literalmente, um programa que calcula
aproximações racionais: `seq x 10` é um racional a no máximo $$1/11$$ de $$x$$. Esse é o ponto de
partida da aritmética real exata, em que os reais são representados por programas assim e
calculados com a precisão que se quiser.

## Referências

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Bishop. _Foundations of Constructive Analysis_. McGraw-Hill, 1967.
- E. Bishop e D. Bridges. _Constructive Analysis_. Springer, 1985 (capítulo 2).
- D. Bridges e F. Richman. _Varieties of Constructive Mathematics_. Cambridge University Press, 1987.
- The Univalent Foundations Program. _Homotopy Type Theory_, capítulo 11 (reais de Cauchy e de Dedekind), 2013.
