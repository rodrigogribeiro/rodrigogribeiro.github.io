---
layout: post
lang: en
alt_url: /pt/blog/2027/reais-como-sequencias-de-cauchy/
permalink: /blog/2027/reals-as-cauchy-sequences/
title: "Constructing the number systems in Agda, part 4: the reals as Cauchy sequences"
description: "A second construction of the real numbers, as Cauchy sequences of rationals in the style of Bishop: fully constructive, checked with --safe, and isomorphic to the Dedekind reals once excluded middle is allowed."
date: 2027-01-26
tags: [Agda, formalization, number systems, real numbers, constructive mathematics]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

The [previous post](/blog/2027/constructing-the-reals/) built the real numbers as Dedekind cuts,
following Chapter 5 of the book _A Construção dos Números_, by Jamil Ferreira. That construction
needed classical logic in several places: to prove that the order is total, to form suprema, to
choose decimal digits. This post goes beyond the book and presents the other classical
construction of ℝ, due to Cantor and Méray: a real number is a **Cauchy sequence of rationals**.

We follow the version of Errett Bishop, from _Foundations of Constructive Analysis_ (1967), which
has a remarkable property: it works **without excluded middle**. The whole module is checked with
Agda's `--safe` option, which forbids postulates. In the last section we compare the two
constructions and show that, classically, they give the same real numbers.

As in the previous posts, all the code is taken verbatim from the formalization (Agda 2.7.0.1,
standard library 2.2), available, with a `flake.nix`, in the
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
folder of this site's repository, in the files `CauchyReals.agda` and `CauchyDedekind.agda`.

## Regular sequences

The usual definition says that a sequence $$(x_n)$$ of rationals is Cauchy when for every
$$\varepsilon > 0$$ there is an $$N$$ such that $$|x_m - x_n| < \varepsilon$$ for all
$$m, n \ge N$$. Constructively, an existence statement must come with a way of finding the
witness, so a Cauchy sequence would have to carry a function $$\varepsilon \mapsto N$$: a
_modulus of convergence_. Bishop's idea is to fix the modulus once and for all. A real number is
a **regular** sequence, one whose $$n$$-th term is within $$1/(n+1)$$ of the limit:

$$
|x_m - x_n| \le \frac{1}{m+1} + \frac{1}{n+1} \quad \text{for all } m, n.
$$

In Agda, a real number is a record with the sequence and the proof of regularity:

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

where `1/suc n` is the rational $$1/(n+1)$$. Note that this type lives in `Set`: a sequence is a
function from ℕ to ℚ, a "small" object, while a Dedekind cut is a predicate on ℚ and lives in
`Set₁`. The size problems of the previous post, which needed excluded middle as a form of
propositional resizing, do not arise here.

Different sequences may represent the same real: $$1, 1, 1, \ldots$$ and
$$1 + \tfrac{1}{2}, 1 + \tfrac{1}{3}, \ldots$$, for example. Two regular sequences are equal when
their terms are within the sum of their errors:

```haskell
-- Two reals are equal when their n-th terms are within 2/(n+1).
infix 4 _≃_

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≃-bound : ∀ n → ∣ seq x n -q seq y n ∣ ≤q 1/suc n +q 1/suc n
open _≃_ public
```

Reflexivity and symmetry are immediate; transitivity is not. From $$x \simeq y$$ and
$$y \simeq z$$ we only get $$|x_n - z_n| \le 4/(n+1)$$, twice too much. The trick (Bishop's Lemma
2.3) is to pass through a far away index $$m$$, where all three sequences are very close, and to
use the Archimedean property of ℚ to remove the extra error: if a bound holds up to an arbitrarily
small rational, it holds exactly.

The rationals are the constant sequences:

```haskell
-- A rational is the constant sequence.
ι : ℚ → ℝ
seq (ι q) _   = q
reg (ι q) m n = ∼⇒∣-∣≤ (∼-refl (sum-nonneg m n))
```

## Addition: sampling further out

Adding term by term does not quite work: $$x_n + y_n$$ has error $$2/(n+1)$$, not $$1/(n+1)$$.
The solution is to sample the summands further out, where they are twice as precise:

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

The definitions use **copatterns**: a real is defined by giving its sequence (`seq`) and its
regularity proof (`reg`) separately. The laws of an abelian group follow from the corresponding
laws of ℚ, plus a little bookkeeping of errors.

## The order, constructively

When is a real positive? Not when it is "not ≤ 0": that would be a negation, with no information.
Constructively, $$x > 0$$ must come with **evidence**: an index where the approximation is above
its own error, so that all later terms stay away from zero.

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

Here the contrast with the previous post is sharpest. For Dedekind cuts the order was total,
$$x \le y$$ or $$y \le x$$, proved with excluded middle. For Cauchy sequences totality is **not
provable**: to decide whether $$x \le 0$$ or $$0 \le x$$ we might have to inspect infinitely many
terms. For a binary sequence $$b$$, let $$x$$ be $$0$$ if $$b$$ contains no $$1$$, and
$$(-1)^k/(k+1)$$ if its first $$1$$ is at position $$k$$; this is a regular sequence, computable
from $$b$$. Knowing that $$x \le 0$$ or $$0 \le x$$ would tell us, for every $$b$$, that its first
$$1$$ (if any) is not at an even position, or not at an odd one. This is an omniscience principle
(LLPO) that is not provable constructively. What remains is a weaker, but very useful, principle:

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

If $$x < y$$, the gap between them is a positive rational, and comparing **one** rational
approximation of $$z$$ with rationals (which _is_ decidable) tells us on which side of the gap
$$z$$ falls.

## Multiplication

The product has the same difficulty as the sum, made worse: the error of $$x_n \cdot y_n$$
depends on the **sizes** of $$x$$ and $$y$$. Every real has a bound, computed from its first term
alone:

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

and the factors are sampled at an index large enough to compensate for the bounds of both:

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

Proving the ring laws directly would be painful: in $$(xy)z$$ and $$x(yz)$$ the factors are sampled
at different indices, which depend on the bounds of different reals. The formalization proves a
single tool instead: a rational sequence $$p$$ _approximates_ $$x$$ if the terms of $$x$$ are close
to the $$p_m$$, with an error that goes to zero; two reals approximated by the same sequence are
equal; and approximations are compatible with the operations.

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

With it, each ring law is a single line, reduced to the same law in ℚ:

```haskell
*-assoc : ∀ x y z → (x * y) * z ≃ x * (y * z)
*-assoc x y z = approx-≃ (approx-* (x * y) z (approx-* x y (ax x) (ax y)) (ax z))
                         (approx-* x (y * z) (ax x) (approx-* y z (ax y) (ax z)))
                         (λ m → Q.*-assoc (seq x m) (seq y m) (seq z m))
```

The result, `ℝ-commutativeRing`, is a commutative ring in the sense of Agda's standard library.

## Inverses and apartness

A positive real has an inverse: from some index on its terms are above a positive rational
$$c$$, and then $$1/x_i$$ is regular if the index $$i$$ is chosen large enough, since
$$|1/a - 1/b| \le |a - b|/c^2$$:

```haskell
-- Bishop's Lemma 2.9, adapted.  Let x m ≥ c > 0 for all m ≥ N (a
-- PosBound), and let L be a natural number above 1/c².  The inverse of
-- x is the sequence
--     (x⁻¹) n = 1 / x i,   with  i = (L + 1)(n + 1) − 1 + N,
-- regular because  ∣ 1/x i − 1/x j ∣ ≤ ∣ x i − x j ∣ / c².
module Inverse (x : ℝ) (b : PosBound x) where
```

Which reals are invertible? Classically, those different from zero. Constructively, "different"
is a weak notion: $$\lnot(x \simeq 0)$$ only says that $$x = 0$$ leads to a contradiction, and gives
no index where $$x$$ is visibly away from zero. The useful notion is **apartness**:

```haskell
-- Apartness: x # y when x and y are separated by a positive gap.  This,
-- not ¬ (x ≃ y), is the constructive notion of being different.
infix 4 _#_

_#_ : ℝ → ℝ → Set
x # y = x < y ⊎ y < x
```

and a real apart from zero has an inverse:

```haskell
inverse-of : (x : ℝ) → x # 0ℝ → Σ[ y ∈ ℝ ] (x * y ≃ 1ℝ)
```

So these reals are not an ordered field in the sense of the second post. The formalization
explains exactly why:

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

## Completeness

For Dedekind cuts, completeness was the least upper bound property. For Cauchy sequences it is
not provable constructively (the supremum of a binary sequence would tell us whether the sequence
contains a $$1$$). What holds is **Cauchy completeness**: every Cauchy sequence of _real_ numbers
converges. First we need a notion of distance between reals; it is stated on the approximating
sequences and proved equivalent to the order-based one, $$-\varepsilon \le x - y \le \varepsilon$$:

```haskell
record _≈[_]_ (x : ℝ) (ε : ℚ) (y : ℝ) : Set where
  constructor within
  field
    near-bound : ∀ n → seq x n ∼[ ε +q (1/suc n +q 1/suc n) ] seq y n
open _≈[_]_ public

_≈ᵒ[_]_ : ℝ → ℚ → ℝ → Set
x ≈ᵒ[ ε ] y = (- ι ε ≤ x - y) × (x - y ≤ ι ε)
```

A first, reassuring result: a real is the limit of its own approximations. This is what the
definition promised: the $$n$$-th term is within $$1/(n+1)$$ of the real number.

```haskell
-- Bishop's estimate  ∣ x − x n ∣ ≤ 1/(n+1).  A real number is within
-- 1/(n+1) of (the embedding of) its own n-th approximation; this is what
-- "the regular sequence x converges to the real number x" means.

approximation : ∀ x n → x ≈[ 1/suc n ] ι (seq x n)
```

A Cauchy sequence of reals comes with its modulus, as discussed at the beginning:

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

The limit is built by a **diagonal** argument: take the terms of the sequence at increasing
indices given by the modulus, and from the $$n$$-th of these reals take its $$(2n+1)$$-th rational
approximation:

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

The same part of the file proves that ℚ is dense in ℝ and that ℝ is Archimedean. No choice
principle is used: the modulus is part of the data, so the construction of the limit is an
ordinary function.

## Cauchy reals and Dedekind reals

How do the two constructions relate? From a Cauchy real $$x$$ we get a Dedekind cut: the
rationals that lie below one of the intervals $$[x_n - \tfrac{1}{n+1}, x_n + \tfrac{1}{n+1}]$$
that contain $$x$$.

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

This direction is constructive: membership in the cut is a proposition that can be written down
without deciding anything. The map preserves and reflects the order, preserves the rationals and
addition, and is injective.

The converse needs to _produce_ a sequence from a cut: for each $$n$$, a rational $$a_n$$ in the
cut with $$a_n + 1/(n+1)$$ outside it. A cut only tells us which rationals belong to it, not how to
find one near its boundary. The formalization uses the function `approx` of the previous post,
which finds such an element with excluded middle:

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

Putting everything together, the two constructions are isomorphic, as ordered structures with
addition:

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

Classically, then, there is only one real line, and the choice between cuts and sequences is a
matter of convenience. Constructively, without countable choice, the Cauchy reals may be only a
part of the Dedekind reals: the two constructions differ precisely at the step that the
formalization marks as classical.

## Comparing the two constructions

|                | Dedekind cuts (Chapter 5)   | Cauchy sequences (Bishop)              |
| -------------- | --------------------------- | -------------------------------------- |
| A real is      | a set of rationals (`Set₁`) | a function ℕ → ℚ (`Set`)               |
| Logic          | excluded middle             | constructive, `--safe`                 |
| Order          | total                       | cotransitive, with apartness           |
| Inverse of     | every $$x \ne 0$$           | every $$x \mathrel{\#} 0$$             |
| Completeness   | least upper bounds          | Cauchy sequences with modulus converge |
| Approximations | found with excluded middle  | part of the data                       |

The last line deserves a comment. A Cauchy real is, literally, a program that computes rational
approximations: `seq x 10` is a rational within $$1/11$$ of $$x$$. This is the starting point of
exact real arithmetic, where reals are represented by such programs and computed with to any
desired precision.

## References

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Bishop. _Foundations of Constructive Analysis_. McGraw-Hill, 1967.
- E. Bishop and D. Bridges. _Constructive Analysis_. Springer, 1985 (Chapter 2).
- D. Bridges and F. Richman. _Varieties of Constructive Mathematics_. Cambridge University Press, 1987.
- The Univalent Foundations Program. _Homotopy Type Theory_, Chapter 11 (Cauchy and Dedekind reals), 2013.
