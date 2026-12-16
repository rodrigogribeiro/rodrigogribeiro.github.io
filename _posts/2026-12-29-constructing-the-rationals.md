---
layout: post
lang: en
alt_url: /pt/blog/2026/construcao-dos-racionais/
permalink: /blog/2026/constructing-the-rationals/
title: "Constructing the number systems in Agda, part 2: the rationals"
description: "The rational numbers as fractions of integers: well-defined field operations, the inverse, the order, density, the Archimedean property and countability, and what a proof assistant teaches about representing them."
date: 2026-12-29
tags: [Agda, formalization, number systems, rationals]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

This is the second post of the series on the construction of the number systems in Agda,
following the book _A Construção dos Números_, by Jamil Ferreira. The
[first post](/blog/2026/constructing-the-integers/) built the integers from pairs of natural
numbers; now we build the **rational numbers** from pairs of integers. The pattern is the same (representatives, an equivalence relation, operations that must be shown to be well defined), but the result is richer: a **field**, with a dense, Archimedean order.

As before, all the code below is taken verbatim from the formalization (Agda 2.7.0.1, standard
library 2.2), available, with a `flake.nix`, in the
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
folder of this site's repository.

## Fractions and their equality

In ℤ the equation $$b \cdot x = a$$ has a solution only when $$b$$ divides $$a$$. We add the
missing solutions by representing the quotient $$a / b$$ by the pair $$(a, b)$$, with
$$b \neq 0$$. Two fractions represent the same rational when they are proportional:

$$
\frac{a}{b} \sim \frac{c}{d} \iff a \cdot d = c \cdot b .
$$

Every class contains a fraction with a **positive** denominator (multiply numerator and
denominator by $$-1$$ if needed). The formalization stores rationals in that form, which makes
the order much simpler, and provides the general constructor `fraction` for any non-zero
denominator. A rational is a record with a numerator, a denominator and a proof that the
denominator is positive:

```haskell
-- The positivity proof is *irrelevant*: two fractions with the same
-- numerator and denominator are the same, whatever proof was used.  This
-- keeps the type checker from comparing (large) proof terms.
record ℚ : Set where
  constructor frac
  field
    num      : ℤ
    den      : ℤ
    .den-pos : Pos den
open ℚ public

-- The positivity of the denominator, recovered in relevant form
-- (positivity of an integer is decidable).
den>0 : ∀ q → Pos (den q)
den>0 (frac n d d>0) = recompute (0ℤ Z.<? d) d>0
```

and the equality of rationals is the relation above:

```haskell
-- a/b ~ c/d  ⇔  a·d = c·b
infix 4 _≈_
record _≈_ (p q : ℚ) : Set where
  constructor ≈ᵠ
  field
    unwrap : num p *ℤ den q ≈ℤ num q *ℤ den p
open _≈_ public
```

Two details are worth explaining.

The dot in `.den-pos` makes the positivity proof **irrelevant**: Agda considers any two proofs
of `Pos den` equal and never looks inside them. This is not a cosmetic choice. Without it,
whenever the type checker compares two rationals it also compares their positivity proofs (large terms built from the order lemmas of ℤ), and one proof about the inverse took almost
four minutes to check. With the irrelevant field it takes milliseconds. When we do need the
proof in a computation (for instance, to cancel a positive denominator), `den>0` rebuilds it
with `recompute`, which is possible because positivity of an integer is decidable.

The second detail is again the use of a record for the equivalence, `≈ᵠ`, so that Agda can
infer the rationals involved from the type of a proof.

Transitivity is where the positive denominators pay off: from $$ad = cb$$ and $$cf = ed$$ we
get $$(af)d = (eb)d$$, and since $$d > 0$$ it can be cancelled:

```haskell
≈-trans : ∀ {p q r} → p ≈ q → q ≈ r → p ≈ r
≈-trans {frac a b _} {y@(frac c d _)} {frac e f _} (≈ᵠ p) (≈ᵠ q) =
  ≈ᵠ (Z.*-cancelʳ-≈-pos (den>0 y) (begin
    (a *ℤ f) *ℤ d     ≈⟨ solve #3 (λ a f d → (a :* f) :* d := (a :* d) :* f) Z.≈-refl a f d ⟩
    (a *ℤ d) *ℤ f     ≈⟨ Z.*-cong p (Z.≈-refl {f}) ⟩
    (c *ℤ b) *ℤ f     ≈⟨ solve #3 (λ c b f → (c :* b) :* f := (c :* f) :* b) Z.≈-refl c b f ⟩
    (c *ℤ f) *ℤ b     ≈⟨ Z.*-cong q (Z.≈-refl {b}) ⟩
    (e *ℤ d) *ℤ b     ≈⟨ solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b ⟩
    (e *ℤ b) *ℤ d     ∎))
  where open ZR
```

## Operations

The operations are the familiar ones; the denominator of a sum or product is the product of the
denominators, which is positive:

```haskell
-- a/b + c/d = (a·d + c·b)/(b·d)
_+_ : ℚ → ℚ → ℚ
frac a b b>0 + frac c d d>0 = frac (a *ℤ d +ℤ c *ℤ b) (b *ℤ d) (Z.pos*pos b>0 d>0)

-_ : ℚ → ℚ
- frac a b b>0 = frac (-ℤ a) b b>0

_-_ : ℚ → ℚ → ℚ
p - q = p + (- q)

-- a/b · c/d = (a·c)/(b·d)
_*_ : ℚ → ℚ → ℚ
frac a b b>0 * frac c d d>0 = frac (a *ℤ c) (b *ℤ d) (Z.pos*pos b>0 d>0)
```

Well-definedness and all the field laws are identities between integers, so they are proved
by the ring solver for ℤ built in the previous post. For instance, associativity of addition
is a polynomial identity in six integer variables:

```haskell
+-assoc : ∀ p q r → (p + q) + r ≈ p + (q + r)
+-assoc (frac a b _) (frac c d _) (frac e f _) = ≈ᵠ (solve #6
  (λ a b c d e f → ((a :* d :+ c :* b) :* f :+ e :* (b :* d)) :* (b :* (d :* f))
                 := (a :* (d :* f) :+ (c :* f :+ e :* d) :* b) :* ((b :* d) :* f))
  Z.≈-refl a b c d e f)
```

## The inverse

The inverse of $$a/b$$, for $$a \neq 0$$, is $$b/a$$, but to keep the denominator positive
we must look at the sign of $$a$$: if $$a < 0$$ the inverse is $$(-b)/(-a)$$. The comparison
result is passed as an argument to an auxiliary function, and so is the proof that $$a \neq 0$$:

```haskell
inverse : (a b : ℤ) → .(Pos b) → Z.Tri a 0ℤ → ¬ (a ≈ℤ 0ℤ) → ℚ
inverse a b b>0 (Z.tri< a<0) _   = frac (-ℤ b) (-ℤ a) (Z.<-resp-≈ Z.-0≈0 Z.≈-refl (Z.neg-anti-< a<0))
inverse a b b>0 (Z.tri≈ a≈0) a≉0 = ⊥-elim (a≉0 a≈0)
inverse a b b>0 (Z.tri> 0<a) _   = frac b a 0<a
```

```haskell
_⁻¹ : (p : ℚ) → {¬ (p ≈ 0ℚ)} → ℚ
_⁻¹ (frac a b b>0) {p≉0} = inverse a b b>0 (Z.compare a 0ℤ) (λ a≈0 → p≉0 (num≈0⇒≈0 a≈0))
```

The structure of these few lines is the result of several lessons about _how_ a proof assistant
checks proofs. A naïve proof of $$p \cdot p^{-1} \approx 1$$ by case analysis on the sign of the
numerator made Agda evaluate the comparison of two _variables_ symbolically, again and again,
until it ran out of memory (it was using 29 GB when the operating system killed it). The fix
is a general principle that appears throughout the development: **never analyse a complicated
expression; prove the result for a variable, and instantiate it afterwards**. Here, the proof
of correctness (`inverse-correct`) is by case analysis on the comparison result `t`, which is a
variable; the definition of `_⁻¹` then just plugs in `Z.compare a 0ℤ`.

## The order

With positive denominators, the order is defined by cross-multiplication:

```haskell
record _≤_ (p q : ℚ) : Set where
  constructor ≤ᵠ
  field
    unwrap≤ : num p *ℤ den q ≤ℤ num q *ℤ den p
```

As with every relation on a quotient, we must check that it does not depend on the
representatives. The proof multiplies the hypothesis by the (positive) product of the other
denominators and cancels:

```haskell
≤-resp-≈ : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → p ≤ q → p′ ≤ q′
≤-resp-≈ {p@(frac a b _)} {p′@(frac a′ b′ _)} {q@(frac c d _)} {q′@(frac c′ d′ _)} (≈ᵠ e₁) (≈ᵠ e₂) (≤ᵠ le) =
  ≤ᵠ (Z.*-cancelʳ-≤-pos (dd>0 p q) (Z.≤-resp-≈ l r (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (dd>0 p′ q′)) le)))
  where
    open ZR
    l : (a *ℤ d) *ℤ (b′ *ℤ d′) ≈ℤ (a′ *ℤ d′) *ℤ (b *ℤ d)
    l = begin
      (a *ℤ d) *ℤ (b′ *ℤ d′)   ≈⟨ solve #4 (λ a d b′ d′ → (a :* d) :* (b′ :* d′) := (a :* b′) :* (d :* d′)) Z.≈-refl a d b′ d′ ⟩
      (a *ℤ b′) *ℤ (d *ℤ d′)   ≈⟨ Z.*-cong e₁ (Z.≈-refl {d *ℤ d′}) ⟩
      (a′ *ℤ b) *ℤ (d *ℤ d′)   ≈⟨ solve #4 (λ a′ b d d′ → (a′ :* b) :* (d :* d′) := (a′ :* d′) :* (b :* d)) Z.≈-refl a′ b d d′ ⟩
      (a′ *ℤ d′) *ℤ (b *ℤ d)   ∎
    r : (c *ℤ b) *ℤ (b′ *ℤ d′) ≈ℤ (c′ *ℤ b′) *ℤ (b *ℤ d)
    r = begin
      (c *ℤ b) *ℤ (b′ *ℤ d′)   ≈⟨ solve #4 (λ c b b′ d′ → (c :* b) :* (b′ :* d′) := (c :* d′) :* (b :* b′)) Z.≈-refl c b b′ d′ ⟩
      (c *ℤ d′) *ℤ (b *ℤ b′)   ≈⟨ Z.*-cong e₂ (Z.≈-refl {b *ℤ b′}) ⟩
      (c′ *ℤ d) *ℤ (b *ℤ b′)   ≈⟨ solve #4 (λ c′ d b b′ → (c′ :* d) :* (b :* b′) := (c′ :* b′) :* (b :* d)) Z.≈-refl c′ d b b′ ⟩
      (c′ *ℤ b′) *ℤ (b *ℤ d)   ∎
```

The chapter then proves that the order is total and decidable, that it is compatible with
addition and with multiplication by non-negative rationals, and the properties that make ℚ
different from ℤ.

**Density.** Between any two rationals there is another one, their average:

```haskell
mid : ℚ → ℚ → ℚ
mid p q = half (p + q)

density : ∀ {p q} → p < q → p < mid p q × mid p q < q
density {p} {q} p<q =
  <-resp-≈ (half-double p) ≈-refl (half-mono-< (+-monoʳ-< p p<q)) ,
  <-resp-≈ ≈-refl (half-double q) (half-mono-< (+-monoˡ-< q p<q))
```

**The Archimedean property.** Every rational is smaller than some natural number, and, more
usefully, for every $$\varepsilon > 0$$ every rational is smaller than some multiple
$$n \cdot \varepsilon$$: however small $$\varepsilon$$ is, enough copies of it exceed any
given number:

```haskell
archimedean : ∀ q → ∃[ n ] (q < ↑ (⁺ n))
archimedean q@(frac a b _) = suc Z.∣ a ∣ , <ᵠ (Z.≤-<-trans
  (Z.≤-trans (Z.≤-reflexive (Z.*-identityʳ a)) (Z.x≤⁺∣x∣ a))
```

```haskell
archimedean-ε : ∀ {ε} → 0ℚ < ε → ∀ q → ∃[ n ] (q < ↑ (⁺ n) * ε)
```

Both properties are essential in the next post: density gives "room" inside Dedekind cuts,
and the Archimedean property is what makes the additive inverse of a real number work.

## ℚ is countable

Although the rationals are dense (there are infinitely many between any two of them), they are still countable. The list of the previous post, which enumerates the pairs of natural
numbers along the diagonals, combined with the enumeration of ℤ, lists every fraction
$$i/(j + 1)$$:

```haskell
ℚ-countable : Z.Countable ℚ-setoid
ℚ-countable = record { list = list ; complete = complete }
  where
    open Z.Enumerable Z.ℤ-enumerable using (to; from; to∘from)
    entry : ℕ × ℕ → ℚ
    entry (i , j) = to i /suc j
    list : ℕ → ℚ
    list n = entry (Z.unpair n)
    complete : ∀ q → ∃[ n ] (list n ≈ q)
    complete q@(frac a b _) with Z.pos⇒∃ (den>0 q)
    ... | k , b≈ with Z.Countable.complete Z.ℕ×ℕ-countable (from a , k)
    ...   | n , e = n , ≡.subst (λ t → entry t ≈ q) (≡.sym e)
                          (≈ᵠ (Z.*-cong (to∘from a) b≈))
```

## ℚ as an ordered field

Section 4.4 of the book collects these properties under a single notion: an **ordered field**
is a field with a total order compatible with addition, and such that the product of
non-negative elements is non-negative. The formalization states it once, for any set with an
equivalence relation, so that it can be reused:

```haskell
-- The carrier may live in any universe (ℝ, a type of predicates on ℚ,
-- lives in Set₁); the relations are always propositions in Set.
record IsOrderedField {a : Level} {A : Set a} (_≈′_ _≤′_ : A → A → Set)
                      (_+′_ _*′_ : A → A → A) (-′_ : A → A) (0# 1# : A) : Set a where
  field
    isEquivalence : IsEquivalence _≈′_
    +-congᶠ     : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → (x +′ y) ≈′ (x′ +′ y′)
    *-congᶠ     : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → (x *′ y) ≈′ (x′ *′ y′)
    -‿congᶠ     : ∀ {x y} → x ≈′ y → (-′ x) ≈′ (-′ y)
    +-assocᶠ    : ∀ x y z → ((x +′ y) +′ z) ≈′ (x +′ (y +′ z))
    +-commᶠ     : ∀ x y → (x +′ y) ≈′ (y +′ x)
    +-identityˡᶠ : ∀ x → (0# +′ x) ≈′ x
    +-inverseˡᶠ : ∀ x → ((-′ x) +′ x) ≈′ 0#
    *-assocᶠ    : ∀ x y z → ((x *′ y) *′ z) ≈′ (x *′ (y *′ z))
    *-commᶠ     : ∀ x y → (x *′ y) ≈′ (y *′ x)
    *-identityˡᶠ : ∀ x → (1# *′ x) ≈′ x
    distribˡᶠ   : ∀ x y z → (x *′ (y +′ z)) ≈′ ((x *′ y) +′ (x *′ z))
    0≉1ᶠ        : ¬ (0# ≈′ 1#)
    *-inverseᶠ  : ∀ x → ¬ (x ≈′ 0#) → ∃[ y ] ((x *′ y) ≈′ 1#)
    ≤-resp-≈ᶠ   : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → x ≤′ y → x′ ≤′ y′
    ≤-reflᶠ     : ∀ {x} → x ≤′ x
    ≤-transᶠ    : ∀ {x y z} → x ≤′ y → y ≤′ z → x ≤′ z
    ≤-antisymᶠ  : ∀ {x y} → x ≤′ y → y ≤′ x → x ≈′ y
    ≤-totalᶠ    : ∀ x y → (x ≤′ y) ⊎ (y ≤′ x)
    +-mono-≤ᶠ   : ∀ {x y} z → x ≤′ y → (x +′ z) ≤′ (y +′ z)
    *-nonnegᶠ   : ∀ {x y} → 0# ≤′ x → 0# ≤′ y → 0# ≤′ (x *′ y)
```

Every ordered field satisfies, for instance, $$0 \le x \cdot x$$, and hence $$-1$$ is never
non-negative:

```haskell
0≤x*x : ∀ x → 0# ≤′ (x *′ x)
0≤x*x x with ≤-totalᶠ 0# x
... | inj₁ 0≤x = *-nonnegᶠ 0≤x 0≤x
... | inj₂ x≤0 = ≤-resp-≈ᶠ refl~ square (*-nonnegᶠ 0≤-x 0≤-x)
  where
    0≤-x = nonpos⇒neg-nonneg x≤0
    -- (−x)(−x) = −(x·(−x)) = −(−(x·x)) = x·x
    square : ((-′ x) *′ (-′ x)) ≈′ (x *′ x)
    square = trans~ (sym~ (-‿distribˡ-* x (-′ x)))
             (trans~ (-‿congᶠ (sym~ (-‿distribʳ-* x x))) (-‿involutive (x *′ x)))
```

This small lemma will reappear in the last chapter of the book: since $$i^2 = -1$$, no order
can turn the complex numbers into an ordered field. And ℚ is an instance:

```haskell
ℚ-isOrderedField : IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0ℚ 1ℚ
ℚ-isOrderedField = record
  { isEquivalence = ≈-isEquivalence
  ; +-congᶠ = +-cong ; *-congᶠ = *-cong ; -‿congᶠ = -‿cong
  ; +-assocᶠ = +-assoc ; +-commᶠ = +-comm ; +-identityˡᶠ = +-identityˡ ; +-inverseˡᶠ = +-inverseˡ
  ; *-assocᶠ = *-assoc ; *-commᶠ = *-comm ; *-identityˡᶠ = *-identityˡ ; distribˡᶠ = *-distribˡ-+
  ; 0≉1ᶠ = 0≉1
  ; *-inverseᶠ = λ x x≉0 → _⁻¹ x {x≉0} , *-inverseʳ x {x≉0}
  ; ≤-resp-≈ᶠ = ≤-resp-≈ ; ≤-reflᶠ = ≤-refl ; ≤-transᶠ = ≤-trans ; ≤-antisymᶠ = ≤-antisym
  ; ≤-totalᶠ = ≤-total ; +-mono-≤ᶠ = λ z x≤y → +-monoˡ-≤ z x≤y ; *-nonnegᶠ = nonneg*nonneg }
```

## What ℚ is missing

The rationals have everything an algebraist could want, but they have **holes**: the equation
$$x^2 = 2$$ has no rational solution, and the set of rationals whose square is less than 2 has
no least upper bound in ℚ. Filling these holes is the subject of the next post, where the real
numbers are built as **Dedekind cuts** of rationals, and where, for the first time in the
series, we will need classical logic.

## References

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Landau. _Foundations of Analysis_. Chelsea, 1951.
- The Agda Team. _Agda documentation: irrelevance and opaque definitions_.
