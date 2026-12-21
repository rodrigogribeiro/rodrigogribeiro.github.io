---
layout: post
lang: en
alt_url: /pt/blog/2026/construcao-dos-inteiros/
permalink: /blog/2026/constructing-the-integers/
title: "Constructing the number systems in Agda, part 1: the integers"
description: "How the integers are built from pairs of natural numbers, and what it takes to formalize the construction in Agda: quotients, well-defined operations, order and countability."
date: 2026-12-15
tags: [Agda, formalization, number systems, integers]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

> "God made the integers; all else is the work of man."
>
> Leopold Kronecker (1823–1891)

This is the first post of a series about the **construction of the number systems**: starting
from the natural numbers, we build the integers, the rationals and the real numbers, and
formalize every step in Agda. The series follows the table of contents of the book
_A Construção dos Números_, by Jamil Ferreira (SBM), which presents these constructions to
undergraduate students; the formalization has one Agda module per chapter of the book.

| Post             | Construction                       | Chapter of the book |
| ---------------- | ---------------------------------- | ------------------- |
| **1 (this one)** | ℤ as pairs of natural numbers      | 3                   |
| 2                | ℚ as pairs of integers (fractions) | 4                   |
| 3                | ℝ as Dedekind cuts of rationals    | 5                   |
| 4                | ℝ as Cauchy sequences of rationals | beyond the book     |

Every piece of Agda code below is taken verbatim from the formalization, which is checked by
Agda 2.7.0.1 with the standard library 2.2. The complete development, including a `flake.nix`
that installs everything needed to check it, is in the
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
folder of this site's repository.

## The starting point: natural numbers

Chapter 2 of the formalization defines the natural numbers from scratch (we do not use the standard library's ℕ) and proves every property we need from Peano's axioms. The definitions
are the usual ones:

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

and the order is defined by "adding something":

```haskell
_≤_ : ℕ → ℕ → Set
m ≤ n = ∃[ k ] (m + k ≡ n)
```

From these definitions the chapter proves the usual laws (associativity, commutativity,
cancellation, distributivity, the order is total and compatible with the operations, the
well-ordering principle, …) and packages them as a _commutative semiring_ of Agda's standard
library. This last step pays off immediately: it gives us a **ring solver**, a procedure that
proves any polynomial identity between natural numbers automatically. We will use it a lot.

## Why pairs?

In ℕ, the equation $$a + x = b$$ has a solution only when $$a \le b$$: subtraction is
partial. The integers are what we get by adding the missing solutions. The idea of the
construction is to represent the "difference" $$a - b$$, which may not exist in ℕ, by the
**pair** $$(a, b)$$ itself.

Different pairs must then represent the same integer: $$(3, 0)$$, $$(4, 1)$$ and
$$(10, 7)$$ all stand for $$3$$, and $$(0, 4)$$, $$(1, 5)$$ for $$-4$$ (these are exactly the
pairs on the cover of the book). When do $$(a, b)$$ and $$(c, d)$$ represent the same
integer? When $$a - b = c - d$$, but we cannot write subtraction yet. The trick is to move
the terms to the other side:

$$
(a, b) \sim (c, d) \iff a + d = c + b .
$$

This is an **equivalence relation**, and an integer is an **equivalence class** of pairs:
$$\mathbb{Z} = (\mathbb{N} \times \mathbb{N}) / \sim$$.

## Quotients in Agda

Agda does not have quotient types (without extensions such as Cubical Agda). The standard way
to formalize a quotient is a **setoid**: we keep the pairs as the elements, and we use the
equivalence relation _as the equality_ of the new type. Chapter 1 of the formalization defines
setoids and shows the correspondence between equivalence relations and partitions. In Chapter
3, an integer is just a pair, written `a ⊖ b`, and `_≈_` is the relation above:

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

Why a `record` for `_≈_`, instead of simply defining `x ≈ y = …`? With a plain definition,
Agda cannot recover the integers `x` and `y` from the type of a proof `p : x ≈ y`, because
the definition computes away. Records are _injective_ type constructors, so the arguments can
be inferred. This small change removes a lot of noise from every proof.

The interesting part of "this is an equivalence relation" is transitivity: from
$$a + d = c + b$$ and $$c + f = e + d$$ we must obtain $$a + f = e + b$$. We add the two
equations and cancel $$c + d$$ on both sides; the solver takes care of the rearrangements:

```haskell
≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {a ⊖ b} {c ⊖ d} {e ⊖ f} (≈ᶻ p) (≈ᶻ q) = ≈ᶻ (N.+-cancelʳ (c N.+ d) (begin
  (a N.+ f) N.+ (c N.+ d)   ≡⟨ solve #4 (λ a f c d → (a :+ f) :+ (c :+ d) := (a :+ d) :+ (c :+ f)) refl a f c d ⟩
  (a N.+ d) N.+ (c N.+ f)   ≡⟨ cong₂ N._+_ p q ⟩
  (c N.+ b) N.+ (e N.+ d)   ≡⟨ solve #4 (λ c b e d → (c :+ b) :+ (e :+ d) := (e :+ b) :+ (c :+ d)) refl c b e d ⟩
  (e N.+ b) N.+ (c N.+ d)   ∎))
  where open ≡-Reasoning
```

## Operations, and why they are well defined

The operations are derived from what $$(a, b)$$ is meant to represent. Since
$$(a - b) + (c - d) = (a + c) - (b + d)$$ and
$$(a - b)(c - d) = (ac + bd) - (ad + bc)$$, we define:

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

But these are operations on _pairs_. To be operations on _integers_ (that is, on classes) they must
not depend on the chosen representatives: if $$x \sim x'$$ then $$x \cdot y \sim x' \cdot y$$.
This is the step that the informal presentation sometimes glosses over, and the formalization
makes it unavoidable. Here is the proof for multiplication (in its left argument; the right
one follows by commutativity): the hypothesis $$a + b' = a' + b$$ is multiplied by $$c$$ and
by $$d$$, and everything else is a polynomial identity:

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

## The ring laws, by computation

With the operations in place, each algebraic law of ℤ becomes an identity between natural
numbers. For instance, associativity of multiplication: unfolding both sides, we must check a
polynomial identity in six variables, and the solver does it:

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

All the laws of a commutative ring are proved this way, and then packaged as a
`CommutativeRing` of the standard library, which, in turn, gives us a ring solver **for ℤ**,
used heavily in the next post.

### An engineering note: opaque operations

There is a subtlety that only shows up in a formalization. If Agda is free to unfold `_*_`
whenever it compares two terms, expressions about integers silently become large expressions
about natural numbers, and type checking gets slower and slower in the later chapters. So the
operations are declared `opaque` (a recent Agda feature): outside the proofs that explicitly
`unfold` them, integers can only be manipulated through the lemmas.

That raises a new problem: the ring solver needs to _compute_ with the coefficients of the
polynomials it normalises (it must know that $$1 + (-1) = 0$$). The solution is to give the
solver its own transparent copies of the operations, together with a proof that the identity
function is a ring homomorphism from the copies to the opaque operations:

```haskell
coefficients⟶ℤ : Coefficients.rawRing -Raw-AlmostCommutative⟶ ℤ-almostCommutativeRing
coefficients⟶ℤ = record
  { ⟦_⟧ = λ x → x
  ; +-homo = +ᶜ≈+ ; *-homo = *ᶜ≈* ; -‿homo = -ᶜ≈-
  ; 0-homo = ≈-refl ; 1-homo = ≈-refl }
```

In the rational numbers the same trick, applied once more, brought the type-checking time of
a chapter from several minutes down to a few seconds.

## Every integer is n or −(n+1)

Each class has a simplest representative: $$(n, 0)$$ or $$(0, n+1)$$. This normal form is used
whenever we need to argue by cases on the sign:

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

For example, ℤ has **no zero divisors**: the proof reduces each of the four sign
combinations to the corresponding fact about ℕ:

```haskell
*-zero-divisors : ∀ x y → x * y ≈ 0ℤ → x ≈ 0ℤ ⊎ y ≈ 0ℤ
```

## The order

Again we transfer a definition from "differences" to sums: $$a - b \le c - d$$ becomes

```haskell
record _≤_ (x y : ℤ) : Set where
  constructor ≤ᶻ
  field
    unwrap≤ : pos x N.+ neg y N.≤ pos y N.+ neg x
```

A convenient characterisation, used in almost every proof about the order, says that
$$x \le y$$ exactly when $$y$$ is $$x$$ plus a natural number:

```haskell
≤⇒∃ : ∀ {x y} → x ≤ y → ∃[ k ] (y ≈ x + ⁺ k)
```

From it the chapter proves that ≤ is a total order, compatible with addition and with
multiplication by non-negative integers, that there is no integer strictly between $$x$$ and
$$x + 1$$, and (essential for the next post) that a **positive factor can be cancelled**:

```haskell
*-cancelʳ-≤-pos : ∀ {z} → Pos z → ∀ {x y} → x * z ≤ y * z → x ≤ y
*-cancelʳ-≤-pos 0<z {x} {y} le = ≮⇒≥ λ y<x → ≤⇒≯ le (*-monoʳ-<-pos 0<z y<x)
```

## Countable sets

Section 3.4 of the book discusses countable sets and the Continuum Hypothesis. For quotient
sets, "countable" must be stated up to the equivalence relation:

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

The integers are **enumerable**: the list $$0, -1, 1, -2, 2, \ldots$$ is a bijection
$$\mathbb{N} \to \mathbb{Z}$$. Its definition uses the parity of the position:

```haskell
toP : ∀ {n} → Parity n → ℤ
toP (even k) = ⁺ k
toP (odd k)  = -[ suc k ]

to : ℕ → ℤ
to n = toP (parity n)
```

and the formalization proves that it is a bijection compatible with $$\sim$$. Similarly, the
pairs of natural numbers can be listed along the diagonals, the list that, in the next post,
shows that the rationals are countable too:

```haskell
next : ℕ × ℕ → ℕ × ℕ
next (zero  , b) = suc b , 0
next (suc a , b) = a , suc b

unpair : ℕ → ℕ × ℕ
unpair zero    = 0 , 0
unpair (suc n) = next (unpair n)
```

Not every set is countable. **Cantor's theorem** says that the infinite binary sequences
(equivalently, the subsets of ℕ) cannot be listed: given any list, the sequence that differs
from the $$n$$-th element at position $$n$$ is missing from it.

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

This is the starting point of the **Continuum Hypothesis**: is there a set strictly between
the naturals and the binary sequences (or the reals) in size? Gödel and Cohen showed that the
question cannot be settled from the usual axioms of set theory. We will state it formally in
the post about the real numbers.

## What comes next

With ℤ in hand (a commutative ring without zero divisors, with a compatible total order), the next post builds the **rational numbers** as fractions of integers: the same pattern of
pairs and an equivalence relation, now with a field as the result, and with the first serious
encounter with the limits of computation inside a proof assistant.

## References

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Landau. _Foundations of Analysis_. Chelsea, 1951.
- The Agda Team. _Agda documentation: opaque definitions_.
