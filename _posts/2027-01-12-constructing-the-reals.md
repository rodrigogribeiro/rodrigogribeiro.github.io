---
layout: post
lang: en
alt_url: /pt/blog/2027/construcao-dos-reais/
permalink: /blog/2027/constructing-the-reals/
title: "Constructing the number systems in Agda, part 3: the real numbers"
description: "The real numbers as Dedekind cuts of rationals: order, addition, multiplication, completeness, √2, decimal expansions and uncountability, formalized in Agda, with classical logic isolated in a single postulate."
date: 2027-01-12
tags: [Agda, formalization, number systems, real numbers]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

This is the third post of the series on the construction of the number systems in Agda, following
the book _A Construção dos Números_, by Jamil Ferreira. The
[first post](/blog/2026/constructing-the-integers/) built ℤ from pairs of naturals, and the
[second](/blog/2026/constructing-the-rationals/) built ℚ from pairs of integers. Both were
_algebraic_ constructions: we added solutions to equations. The real numbers are different. They
are added to fill the **holes** in ℚ (there is no rational whose square is 2), and the construction is, in an essential way, about **sets** of rationals.

All the code below is taken verbatim from the formalization (Agda 2.7.0.1, standard library 2.2),
available, with a `flake.nix`, in the
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
folder of this site's repository.

## Dedekind cuts

Dedekind's idea is to identify a real number with the set of rationals **below** it. Which sets
of rationals arise this way? Exactly those that are non-empty, not all of ℚ, closed downwards,
and without a largest element. Such a set is called a (lower) **Dedekind cut**:

```haskell
record ℝ : Set₁ where
  constructor cut
  field
    L         : ℚ → Set                                 -- the lower part
    L-resp    : ∀ {p q} → p ≈q q → L p → L q             -- a set of classes
    inhabited : ∃[ p ] L p                               -- not empty
    bounded   : ∃[ q ] (¬ L q)                           -- not all of ℚ
    down      : ∀ {p q} → L q → p <q q → L p             -- closed downwards
    rounded   : ∀ {p} → L p → ∃[ q ] (p <q q × L q)      -- no largest element
open ℝ public
```

Note the type `Set₁`: a cut is a _predicate_ on ℚ, a function `ℚ → Set`, so the type of all cuts
is "larger" than the types of the previous chapters. This has consequences below.

Each rational $$q$$ gives a cut, $$\{p \mid p < q\}$$; that the result has no largest element
is exactly the density of ℚ, from the previous post:

```haskell
-- The embedding of ℚ: the cut of the rationals smaller than q.
ι : ℚ → ℝ
ι q = record
  { L         = λ p → p <q q
  ; L-resp    = λ p≈p′ p<q → Q.<-resp-≈ p≈p′ Q.≈-refl p<q
  ; inhabited = q -q 1ℚ , Q.below q
  ; bounded   = q , Q.<-irrefl
  ; down      = λ q′<q p<q′ → Q.<-trans p<q′ q′<q
  ; rounded   = λ {p} p<q → Q.mid p q , Q.density p<q
  }
```

But there are cuts that do not come from any rational. The best known one is

$$
\sqrt{2} = \{\, p \in \mathbb{Q} \mid p < 0 \ \text{ or } \ p^2 < 2 \,\}.
$$

We will return to it after building the arithmetic.

## The order, and the first appearance of classical logic

The order of cuts is inclusion, and two cuts are equal when each contains the other. A real is
strictly smaller than another when some rational separates them:

```haskell
record _≤_ (x y : ℝ) : Set where
  constructor ≤ʳ
  field
    ⊆ : ∀ {p} → L x p → L y p
open _≤_ public

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≤₁ : x ≤ y
    ≤₂ : y ≤ x
open _≃_ public

-- x < y when some rational lies in y but not in x.
record _<_ (x y : ℝ) : Set where
  constructor <ʳ
  field
    witness : ℚ
    ∉x      : ¬ L x witness
    ∈y      : L y witness
open _<_ public
```

Is this order **total**? Given cuts $$x$$ and $$y$$, either $$x \subseteq y$$, or some
$$p \in x$$ is not in $$y$$; in the second case every element of $$y$$ is below $$p$$, so
$$y \subseteq x$$. The argument is simple, but it begins with "either … or …" about an
arbitrary proposition, which is the **law of excluded middle**. Constructively, it is not
provable: deciding whether $$x \le y$$ for two arbitrary reals would require inspecting
infinitely many rationals.

The formalization makes this explicit. Chapters 1 to 4 are checked with Agda's `--safe` option,
which forbids postulates. Excluded middle is postulated in a single module, `Classical`, used
only from Chapter 5 on:

```haskell
postulate
  excluded-middle : ∀ {ℓ} (A : Set ℓ) → A ⊎ ¬ A
```

and the totality of the order uses it twice:

```haskell
-- Any two cuts are comparable (this uses excluded middle).
≤-total : ∀ x y → x ≤ y ⊎ y ≤ x
≤-total x y with excluded-middle (x ≤ y)
... | inj₁ x≤y = inj₁ x≤y
... | inj₂ ¬x≤y with excluded-middle (∃[ p ] (L x p × ¬ L y p))
...   | inj₂ ¬∃ = ⊥-elim (¬x≤y (≤ʳ λ {p} p∈x → ¬¬-elim λ p∉y → ¬∃ (p , p∈x , p∉y)))
...   | inj₁ (p , p∈x , p∉y) = inj₂ (≤ʳ λ {q} q∈y → down x p∈x (below y q∈y p∉y))
```

## Addition and the additive inverse

The sum of two cuts is the set of rationals below some $$a + b$$, with $$a \in x$$ and
$$b \in y$$. Each of the four conditions of a cut must be checked, and each uses one of the
properties of ℚ proved in the previous post:

```haskell
-- Addition of cuts:  x + y = { p | p < a + b for some a ∈ x, b ∈ y }.

infixl 6 _+_

_+_ : ℝ → ℝ → ℝ
x + y = record
  { L         = λ p → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (L x a × L y b × p <q a +q b)
  ; L-resp    = λ { p≈p′ (a , b , a∈x , b∈y , p<ab) → a , b , a∈x , b∈y , Q.<-resp-≈ p≈p′ Q.≈-refl p<ab }
  ; inhabited = let (a , a∈x) = inhabited x ; (b , b∈y) = inhabited y
                in (a +q b) -q 1ℚ , a , b , a∈x , b∈y , Q.below (a +q b)
  ; bounded   = let (a′ , a′∉x) = bounded x ; (b′ , b′∉y) = bounded y
                in a′ +q b′ , λ { (a , b , a∈x , b∈y , lt) →
                     Q.<-irrefl (Q.<-trans lt (+-mono-< (below x a∈x a′∉x) (below y b∈y b′∉y))) }
  ; down      = λ { (a , b , a∈x , b∈y , q<ab) p<q → a , b , a∈x , b∈y , Q.<-trans p<q q<ab }
  ; rounded   = λ { {p} (a , b , a∈x , b∈y , p<ab) →
                     Q.mid p (a +q b) , proj₁ (Q.density p<ab) , a , b , a∈x , b∈y , proj₂ (Q.density p<ab) }
  }
```

The additive inverse is subtler. The naïve candidate $$\{-q \mid q \notin x\}$$ fails when $$x$$
is a rational: for $$x = \iota\,0$$ it contains $$0$$, the largest element of a set that should
have none. The fix is to keep a positive gap $$r$$:

```haskell
-_ : ℝ → ℝ
- x = record
  { L         = λ p → Σ[ r ∈ ℚ ] (0ℚ <q r × ¬ L x (-q p -q r))
  ; L-resp    = λ { {p} {p′} p≈p′ (r , 0<r , ∉) → r , 0<r ,
                    λ ∈ → ∉ (L-resp x (cong-sub p≈p′ r) ∈) }
  ; inhabited = let (s , s∉x) = bounded x in
                -q s -q 1ℚ , 1ℚ , Q.0<1 , λ ∈ → s∉x (L-resp x (neg-subq s 1ℚ) ∈)
  ; bounded   = let (a , a∈x) = inhabited x in
                -q a , λ { (r , 0<r , ∉) → ∉ (down x a∈x (lemma a r 0<r)) }
  ; down      = λ { {p} {q} (r , 0<r , ∉) p<q → r , 0<r ,
                    λ ∈ → ∉ (down x ∈ (step p<q r)) }
  ; rounded   = λ { {p} (r , 0<r , ∉) → p +q half r , Q.<+pos (Q.half-pos 0<r) p , half r , Q.half-pos 0<r ,
                    λ ∈ → ∉ (L-resp x (shift p r) ∈) }
  }
```

Proving $$x + (-x) = 0$$ requires one more ingredient: that we can find elements of $$x$$ that
are arbitrarily close to its "boundary". This is where the **Archimedean property** of ℚ enters:
taking steps of size $$w$$ from an element of $$x$$, some step must leave $$x$$, and the
well-ordering of ℕ finds the first one:

```haskell
approx : ∀ x {w} → 0ℚ <q w → Σ[ a ∈ ℚ ] (L x a × ¬ L x (a +q w))
```

## Multiplication

For positive cuts, the product is defined just like the sum (with products of non-negative
elements). The difficulty is the sign: for negative numbers, "the rationals below $$a \cdot b$$"
is not the right set. Textbooks usually define the product by cases on the signs of the factors
and then prove each law in every combination of cases: an explosion of cases that is tedious on
paper and painful in a proof assistant.

The formalization avoids this. Write every real as a difference of two non-negative reals,
$$x = x^+ - x^-$$, where $$x^+ = \max(x, 0)$$ and $$x^- = \max(-x, 0)$$. Then use the product
$$\odot$$ of non-negative cuts on the expansion of $$(x^+ - x^-)(y^+ - y^-)$$:

```haskell
-- The expansion of (a − b)·(c − d) for non-negative a, b, c, d:
--
--   F a b c d = (a ⊙ c + b ⊙ d) − (a ⊙ d + b ⊙ c),
--
-- and x · y = F x⁺ x⁻ y⁺ y⁻.

opaque
  F : ℝ → ℝ → ℝ → ℝ → ℝ
  F a b c d = (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)

  F-def : ∀ a b c d → F a b c d ≃ (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)
  F-def a b c d = ≃-refl

infixl 7 _*_

_*_ : ℝ → ℝ → ℝ
x * y = F (x ⁺) (x ⁻) (y ⁺) (y ⁻)
```

The key lemma says that the result does not depend on how the factors are written as
differences:

```haskell
*-rep : ∀ {x y a b c d} → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ c → 0ℝ ≤ d →
        x ≃ a + - b → y ≃ c + - d → x * y ≃ F a b c d
```

With it, every field law follows from the laws of $$\odot$$ on non-negative reals and from the
group structure of addition, **without any case analysis on signs**. Associativity, for
example: decompose $$x = a - b$$, $$y = c - d$$, $$z = e - f$$, apply `*-rep` to both sides,
and compare two sums of eight products of non-negative reals.

The inverse of a positive real is again a set of rationals, those below $$1/s$$ for some
$$s$$ above $$x$$:

```haskell
-- The inverse of a positive real (Rudin):
--
--   x⁻¹ = { p | p·s < 1 for some rational s > 0 with s ∉ x },
--
-- i.e. the rationals below 1/s for some s above x.

record Recip (x : ℝ) (p : ℚ) : Set where
  constructor recip
  field
    s    : ℚ
    s>0  : 0ℚ <q s
    s∉x  : ¬ L x s
    ps<1 : p *q s <q 1ℚ
```

and, for $$x < 0$$, the inverse is $$-(-x)^{-1}$$. The result is the statement we were after:
**ℝ is an ordered field**, an instance of the same record that, in the previous post, described ℚ:

```haskell
ℝ-isOrderedField : Q.IsOrderedField _≃_ _≤_ _+_ _*_ -_ 0ℝ 1ℝ
ℝ-isOrderedField = record
  { isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }
  ; +-congᶠ = +-cong ; *-congᶠ = *-cong ; -‿congᶠ = -‿cong
  ; +-assocᶠ = +-assoc ; +-commᶠ = +-comm ; +-identityˡᶠ = +-identityˡ ; +-inverseˡᶠ = +-inverseˡ
  ; *-assocᶠ = *-assoc ; *-commᶠ = *-comm ; *-identityˡᶠ = *-identityˡ ; distribˡᶠ = *-distribˡ-+
  ; 0≉1ᶠ = 0≄1
  ; *-inverseᶠ = *-inverse
  ; ≤-resp-≈ᶠ = ≤-resp-≃ ; ≤-reflᶠ = ≤-refl ; ≤-transᶠ = ≤-trans ; ≤-antisymᶠ = ≤-antisym
  ; ≤-totalᶠ = ≤-total ; +-mono-≤ᶠ = λ z x≤y → +-monoˡ-≤ z x≤y ; *-nonnegᶠ = *-nonneg }
```

### An engineering note

Agda represents a cut as a record of functions and proofs, and `_+_` computes to such a record.
When the type checker must solve an equation such as `?x + ?y = a + (b + c)`, it may unfold both
sides into records and compare them field by field, which, for cuts built from other cuts, is
extremely slow. Some lemmas about multiplication took more than 100 seconds. The
`--lossy-unification` option makes Agda solve such equations by matching the arguments, and
brought them down to under 3 seconds. A related lesson: never let Agda compare `ι p` with `ι q`
for syntactically different `p` and `q`, even when they are equal by computation. Since ℚ is a
record, Agda unfolds both cuts and normalizes their proof fields. Lemmas are stated in terms of
membership instead.

## Completeness

What ℚ was missing is the **least upper bound property**: every non-empty set of reals that is
bounded above has a least upper bound. With cuts, the supremum is simply the **union**:

```haskell
UpperBound : SetOfReals ℓ → ℝ → Set (lsuc 0ℓ Level.⊔ ℓ)
UpperBound S u = ∀ x → S x → x ≤ u

BoundedAbove : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
BoundedAbove S = ∃[ u ] UpperBound S u

NonEmpty : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
NonEmpty S = ∃[ x ] S x

-- (No compatibility of S with ≃ is needed for the construction.)
--
-- The supremum of S is the union of the lower parts of its elements:
--   sup S = { p | p ∈ x for some x ∈ S }.
-- Non-emptiness of S makes it inhabited, an upper bound makes it bounded,
-- and it is closed downwards and has no largest element because every
-- lower part has these properties.
sup : (S : SetOfReals ℓ) → NonEmpty S → BoundedAbove S → ℝ
sup S (x₀ , x₀∈S) (u , u-ub) = record
  { L         = λ p → ∥ Σ[ x ∈ ℝ ] (S x × L x p) ∥
  ; L-resp    = λ p≈q h → let (x , x∈S , p∈x) = unsquash h in ∣ x , x∈S , L-resp x p≈q p∈x ∣
  ; inhabited = let (p , p∈x₀) = inhabited x₀ in p , ∣ x₀ , x₀∈S , p∈x₀ ∣
  ; bounded   = let (q , q∉u) = bounded u in
                q , λ h → let (x , x∈S , q∈x) = unsquash h in q∉u (⊆ (u-ub x x∈S) q∈x)
  ; down      = λ h p<q → let (x , x∈S , q∈x) = unsquash h in ∣ x , x∈S , down x q∈x p<q ∣
  ; rounded   = λ h → let (x , x∈S , p∈x) = unsquash h
                          (q , p<q , q∈x) = rounded x p∈x
                      in q , p<q , ∣ x , x∈S , q∈x ∣
  }

module _ (S : SetOfReals ℓ) (ne : NonEmpty S) (bd : BoundedAbove S) where

  -- sup S is an upper bound of S …
  sup-upper : UpperBound S (sup S ne bd)
  sup-upper x x∈S = ≤ʳ λ p∈x → ∣ x , x∈S , p∈x ∣

  -- … and it is the least one.
  sup-least : ∀ u → UpperBound S u → sup S ne bd ≤ u
  sup-least u u-ub = ≤ʳ λ h → let (x , x∈S , p∈x) = unsquash h in ⊆ (u-ub x x∈S) p∈x
```

There is a subtle point hidden in the `∥ … ∥`. The lower part of a cut must be a predicate
`ℚ → Set`, but "some $$x \in S$$ contains $$p$$" quantifies over ℝ, which lives in `Set₁`, so
the proposition is too large. In set theory this problem does not arise, but in type theory the
size of a proposition matters. Excluded middle solves it: every proposition is either true or
false, so it can be replaced by the small proposition `⊤` or `⊥`. This is a form of
**propositional resizing**:

```haskell
-- The small copy of a proposition, and the two directions of the
-- equivalence with the original.
∥_∥ : ∀ {ℓ} → Set ℓ → Set
∥ A ∥ = ⟦ excluded-middle A ⟧

∣_∣ : ∀ {ℓ} {A : Set ℓ} → A → ∥ A ∥
∣_∣ {A = A} = in′ (excluded-middle A)

unsquash : ∀ {ℓ} {A : Set ℓ} → ∥ A ∥ → A
unsquash {A = A} = out′ (excluded-middle A)
```

The Archimedean property of ℝ follows directly from that of ℚ: a rational outside the cut bounds
it, and some natural number is larger than that rational.

```haskell
archimedean : ∀ x → ∃[ n ] (x < ι (↑ (⁺ n)))
archimedean x = n , <ʳ q q∉x q<n
  where
    q : ℚ
    q = proj₁ (bounded x)
    q∉x : ¬ L x q
    q∉x = proj₂ (bounded x)
    n : ℕ
    n = proj₁ (Q.archimedean q)
    q<n : q <q ↑ (⁺ n)
    q<n = proj₂ (Q.archimedean q)
```

## √2

The irrationality of $$\sqrt{2}$$ is proved, over ℕ, by infinite descent: if $$m^2 = 2n^2$$ then
$$m$$ is even, $$m = 2k$$, so $$n^2 = 2k^2$$ and $$n$$ is even too, and so on. We formalize this as strong induction on $$n$$:

```haskell
√2-irrational : ¬ (Σ[ q ∈ ℚ ] (q *q q ≈q two))
```

The cut $$\sqrt{2}$$ itself requires one explicit computation: to show it has no largest
element, from $$p \ge 0$$ with $$p^2 < 2$$ we step up to $$p + h$$, with
$$h = (2 - p^2)/(2p + 2)$$, and check that $$(p + h)^2 < 2$$:

```haskell
√2-L : ℚ → Set
√2-L p = p <q 0ℚ ⊎ p *q p <q two
```

```haskell
√2 : ℝ
√2 = record
  { L         = √2-L
  ; L-resp    = √2-resp
  ; inhabited = 0ℚ -q 1ℚ , inj₁ (Q.below 0ℚ)
  ; bounded   = two , 2∉√2
  ; down      = √2-down
  ; rounded   = √2-rounded
  }
```

Finally, $$\sqrt{2}$$ is a real number that is not the image of any rational:

```haskell
√2-not-rational : ∀ q → ¬ (√2 ≃ ι q)
```

## Decimal expansions

Section 5.3 of the book shows that every real number has a decimal expansion. For
$$0 \le x < 1$$, the formalization chooses the digits greedily: the $$n$$-th digit is the
largest $$j \le 9$$ such that the truncation so far, plus $$j \cdot 10^{-(n+1)}$$, is still
at most $$x$$ (a choice that requires, once again, excluded middle). Then each truncation
approximates $$x$$ from below within $$10^{-n}$$, and $$x$$ is the supremum of its
truncations:

```haskell
trunc-≤ : ∀ n → ι (trunc n) ≤ x
```

```haskell
<-trunc+ : ∀ n → x < ι (trunc n +q 10⁻ n)
```

```haskell
x≃sup : x ≃ sup Truncations truncations-nonempty truncations-bounded
```

Conversely, every sequence of digits defines a real number, the supremum of its truncations.

## ℝ is not countable

In the first post we saw that ℤ and ℚ (and even, in Chapter 6, the algebraic numbers) are countable. ℝ is not. The proof is Cantor's nested-interval argument:

```haskell
-- Cantor's nested-interval argument.  Given any list y₀, y₁, y₂, … of
-- reals, we build a decreasing sequence of rational intervals
-- [a₀, b₀] ⊇ [a₁, b₁] ⊇ … such that yₙ lies strictly outside
-- [aₙ₊₁, bₙ₊₁].  The real number d = sup {aₙ} lies in every interval,
-- hence differs from every yₙ.
--
-- To go from [a, b] to the next interval, split it at two interior
-- points a < t₁ < t₂ < b.  If t₁ < y, keep [a, t₁] (which lies below y);
-- otherwise y ≤ t₁ and we keep [t₂, b] (which lies above y).  Deciding
-- t₁ < y needs excluded middle.  Keeping a gap between t₁ and t₂ makes y
-- lie *strictly* outside the new interval in both cases.
```

```haskell
ℝ-uncountable : ¬ Z.Countable ℝ-setoid
```

Combined with Chapter 6, where the complex numbers are built over any ordered field and the algebraic numbers are shown to be countable, this gives the existence of **transcendental**
real numbers, without exhibiting a single one:

```haskell
-- 6.2  No order makes ℂ an ordered field.
ℂ-is-not-orderable : (_≤ᶜ_ : ℂ → ℂ → Set) → ¬ IsOrderedField _≈ᶜ_ _≤ᶜ_ _+ᶜ_ _*ᶜ_ -ᶜ_ 0ᶜ 1ᶜ
ℂ-is-not-orderable = ℂ-not-orderable ℝ-isOrderedField

-- 6.3  The algebraic reals form a countable set; since ℝ is not
-- countable (Section 5.4), there are transcendental real numbers.
module RealAlgebraic = OrderedAlgebraic ℝ-isOrderedField

algebraic-reals-countable : Countable RealAlgebraic.𝔸-setoid
algebraic-reals-countable = RealAlgebraic.algebraic-countable

transcendental-reals-exist : ∃[ x ] RealAlgebraic.Transcendental x
transcendental-reals-exist = RealAlgebraic.transcendentals-exist R.ℝ-uncountable
```

## The Continuum Hypothesis

We have shown that ℝ is larger than ℕ. Is there a set of intermediate size? The **Continuum
Hypothesis** says no. In the formalization it is just a type:

```haskell
-- (Countable means "listed by ℕ", so the empty set is treated apart.)
ContinuumHypothesis : Set₁
ContinuumHypothesis =
  ∀ (S : SetOfReals 0ℓ) →
    ¬ NonEmpty S ⊎ Z.Countable (subsetoid S) ⊎ Equinumerous (subsetoid S) ℝ-setoid
```

We neither prove it nor refute it, and we cannot: Gödel (1940) showed that it is consistent with
the axioms of set theory, and Cohen (1963) that its negation is consistent too.

## Looking back

The three constructions follow the same pattern: represent the missing numbers by objects we
already have (pairs, fractions, sets), define the equality, and check that everything is
compatible with it. A proof assistant does not let us skip any step. In exchange, it showed us
things the informal presentations hide:

- where classical logic is really needed (the order of ℝ, suprema, decimal digits);
- how the size of a proposition matters;
- how the choice of representation affects proofs (positive denominators, irrelevant proofs,
  differences of non-negative reals).

The complete formalization (six chapters, from Peano's axioms to the quaternions) is type-checked in about a minute and a half, and the `flake.nix` in its folder reproduces the check
with a single `nix flake check`.

The [next post](/blog/2027/reals-as-cauchy-sequences/) goes beyond the book and builds the real
numbers once more, as Cauchy sequences of rationals, this time without classical logic.

## References

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- R. Dedekind. _Stetigkeit und irrationale Zahlen_. Vieweg, 1872.
- W. Rudin. _Principles of Mathematical Analysis_, Chapter 1 (appendix). McGraw-Hill, 1976.
- K. Gödel. _The Consistency of the Continuum Hypothesis_. Princeton University Press, 1940.
- P. Cohen. The independence of the continuum hypothesis. _PNAS_ 50(6), 1963.
