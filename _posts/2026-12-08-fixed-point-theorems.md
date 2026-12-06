---
layout: post
lang: en
alt_url: /pt/blog/2026/teoremas-de-ponto-fixo/
permalink: /blog/2026/fixed-point-theorems/
title: "Fixed-point theorems and their applications: Knaster–Tarski and Banach in Agda"
description: "Two classic fixed-point theorems — Knaster–Tarski for monotone maps on complete lattices and Banach for contractions on complete metric spaces — with proofs, Agda formalizations and an application of each."
date: 2026-12-08
tags: [Agda, fixed points, order theory, metric spaces, formalization]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

Fixed points are everywhere in computer science. The meaning of a recursive definition, the
semantics of a `while` loop, the set of states reachable by a program, the result of a dataflow
analysis, the elements of an inductive type: all of them are fixed points of some function, that
is, solutions of an equation of the form $$x = f(x)$$.

Two theorems explain _why_ such solutions exist, and they do so in two very different ways:

- the **Knaster–Tarski theorem** is about _order_: a monotone function on a complete lattice has a
  least (and a greatest) fixed point;
- the **Banach fixed-point theorem** is about _distance_: a contraction on a complete metric space
  has exactly one fixed point, and iterating the function from any starting point converges to it.

For each theorem, this post presents the statement and its proof, then a formalization in Agda,
and finally an application. The two formalizations also give us two reasoning principles that
show up all the time in programming-language theory: **Park induction** for least fixed points and
the **unique fixed-point principle** for contractions.

All the Agda code in this post was checked with Agda 2.7.0.1 and the standard library 2.3, using
the `--safe` option (no postulates, no unsafe features). The complete files — `KnasterTarski.agda`,
`Reachability.agda` and `Banach.agda` — are in the
[`assets/code/fixed-points`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/fixed-points) folder of this site's repository.

## Part I — The Knaster–Tarski theorem

### Complete lattices and monotone functions

A **partial order** $$(L, \le)$$ is a set with a reflexive, transitive and antisymmetric relation.
It is a **complete lattice** when _every_ subset $$S \subseteq L$$ has a greatest lower bound
(a _meet_) $$\bigwedge S$$ and a least upper bound (a _join_) $$\bigvee S$$. In fact, it is enough
to require all meets: the join of $$S$$ is the meet of the set of its upper bounds.

Some examples:

- the subsets of a set $$A$$, ordered by inclusion, where meets are intersections and joins are
  unions — the example that matters most in computer science;
- the real interval $$[0, 1]$$ with its usual order;
- the natural numbers ordered by divisibility, where meets are greatest common divisors, joins
  are least common multiples and $$0$$ is the top element.

A function $$f : L \to L$$ is **monotone** when $$x \le y$$ implies $$f(x) \le f(y)$$. We call $$x$$
a **pre-fixed point** of $$f$$ when $$f(x) \le x$$, a **post-fixed point** when $$x \le f(x)$$, and a
**fixed point** when $$f(x) = x$$.

### The theorem and its proof

> **Theorem (Knaster–Tarski).** Let $$L$$ be a complete lattice and $$f : L \to L$$ a monotone
> function. Then $$f$$ has a least fixed point, given by
> $$\mu f = \bigwedge \{ x \in L \mid f(x) \le x \}$$, and a greatest fixed point, given by
> $$\nu f = \bigvee \{ x \in L \mid x \le f(x) \}$$. Moreover, the set of fixed points of $$f$$ is
> itself a complete lattice.

Knaster proved the result for the lattice of subsets of a set in 1928; Tarski proved the general
version, together with the fact that the fixed points form a complete lattice, in 1955. Let us
prove the part about the least fixed point; the greatest fixed point is obtained by duality,
exchanging $$\le$$ with $$\ge$$ and meets with joins.

Let $$P = \{ x \mid f(x) \le x \}$$ be the set of pre-fixed points and $$\mu = \bigwedge P$$.

1. **$$\mu$$ is a pre-fixed point.** Take any $$x \in P$$. Since $$\mu$$ is a lower bound of
   $$P$$, we have $$\mu \le x$$; by monotonicity, $$f(\mu) \le f(x)$$; and since $$x \in P$$,
   $$f(x) \le x$$. Hence $$f(\mu) \le x$$ for every $$x \in P$$, that is, $$f(\mu)$$ is a lower
   bound of $$P$$. Since $$\mu$$ is the _greatest_ lower bound, $$f(\mu) \le \mu$$.
2. **$$\mu$$ is a post-fixed point.** Applying $$f$$ to the inequality of step 1 gives
   $$f(f(\mu)) \le f(\mu)$$, so $$f(\mu) \in P$$. As $$\mu$$ is a lower bound of $$P$$,
   $$\mu \le f(\mu)$$.
3. **$$\mu$$ is a fixed point**, by antisymmetry.
4. **$$\mu$$ is the least fixed point.** Every fixed point is in particular a pre-fixed point, so
   it is above $$\mu$$.

The heart of the argument is the property used in steps 2 and 4, which deserves a name:

$$
\frac{f(x) \le x}{\mu f \le x}\quad(\text{Park induction})
$$

To show that the least fixed point is below some $$x$$, it is enough to show that $$x$$ is closed
under $$f$$. When $$L$$ is a lattice of sets, this is nothing but the **principle of induction**:
to show that every element of an inductively defined set has a property, show that the property is
closed under the rules. Dually, the rule $$x \le f(x) \Rightarrow x \le \nu f$$ is the principle of
**coinduction**.

Note that the proof is _not_ an iteration: it defines $$\mu$$ at once, as the meet of a possibly
huge set. When $$f$$ also preserves joins of increasing chains (it is _continuous_), Kleene's
theorem gives the more computational characterization
$$\mu f = \bigvee_{n} f^n(\bot)$$, which is how static analyzers actually compute fixed points.

### Formalization in Agda

We represent a complete lattice by its carrier, its order and an operation `⋀` computing the meet
of any "subset", where a subset of the carrier is a predicate `Carrier → Set ℓ`. Antisymmetry is
stated with respect to Agda's propositional equality `_≡_`.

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

Only meets are required, which, as discussed above, is enough to define a complete lattice. The
theorem is then a direct transcription of the proof. The least fixed point is the meet of the
pre-fixed points, and Park induction is just the fact that the meet is a lower bound:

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

Steps 1–4 of the proof become four short definitions. The proof of `μ-pre` is literally step 1:
for every pre-fixed point `x`, `f μ ≤ f x ≤ x`.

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

Proof assistants are good at exposing hidden assumptions, and this one has an interesting
surprise in store.

### A detour: the size of subsets

The most important instance of the theorem is the lattice of subsets of a set `A`, that is,
predicates `A → Set`. The meet of a family `S` of predicates is their intersection: `a` belongs to
the meet when it belongs to every predicate in `S`. Let us try to define it:

```haskell
⋀ : {A : Set} → ((A → Set) → Set) → (A → Set)
⋀ S a = ∀ (P : _) → S P → P a
```

Agda rejects this definition:

```text
Set₁ != Set
when checking that the expression ∀ P → S P → P a has type Set
```

The intersection quantifies over _all_ predicates `P : A → Set`, and that collection lives in
`Set₁`, one universe above `Set`. A meet over subsets of `A → Set` would have to be a subset of the
same size, and that requires **impredicativity**: the ability to quantify over a type while
defining an element of that same type. Agda's universes are predicative, so the subset lattice is
not an instance of `CompleteLattice` without extra axioms (such as propositional resizing) or
unsafe options (such as `--type-in-type`). Proof assistants with an impredicative sort of
propositions, such as Rocq and Lean, do not have this problem: in Lean's Mathlib, for example, the
least fixed point of a monotone function is defined for any complete lattice, including sets.

There is, however, a more idiomatic way out in Agda. **Inductive types are least fixed points
taken as primitive.** Instead of constructing the least fixed point as a meet, we declare it as an
inductive family and prove that it has exactly the properties given by Knaster–Tarski. That is
our application.

### Application: reachability and inductive invariants

Consider a transition system with a set of states $$S$$, a set of initial states
$$\mathit{Init} \subseteq S$$ and a transition relation $$\to$$. The set of **reachable states**
is the least fixed point of

$$
F(X) = \mathit{Init} \cup \{ s' \mid s \in X,\ s \to s' \},
$$

a monotone function on the subsets of $$S$$. Knaster–Tarski guarantees that the least fixed point
exists, and Park induction gives the fundamental proof principle for safety properties: if a set
of states $$I$$ contains the initial states and is closed under transitions, that is,
$$F(I) \subseteq I$$, then **every reachable state is in $$I$$**. Such an $$I$$ is called an
_inductive invariant_. (The loop invariants of the
[previous post](/blog/2026/separation-logic-assembly-lean/) are a particular case.)

In Agda, we define `F` on predicates and prove that it is monotone:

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

The reachable states are an inductive family, with one constructor for each part of `F`:

```haskell
  -- Reachable states, as an inductive family.
  data Reach : Pred where
    init : ∀ {s}    → Init s → Reach s
    step : ∀ {s′ s} → Reach s′ → Step s′ s → Reach s
```

Now we prove that `Reach` has the properties of the least fixed point. Its _constructors_ say that
it is a pre-fixed point, and its _eliminator_ — the recursive function `Reach-least`, defined by
pattern matching — is exactly Park induction:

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

Note that `Reach-post` is proved exactly as `μ-post` was in the abstract theorem: by Park induction
applied to `F Reach`. The inductive family thus satisfies the characterization of the least fixed
point, without ever forming the impredicative meet.

The invariant principle is then an immediate consequence of Park induction:

```haskell
  -- The invariant principle: an inductive invariant contains every reachable state.
  invariant : ∀ {I : Pred} → Init ⊆ I → (∀ {s s′} → I s → Step s s′ → I s′) → Reach ⊆ I
  invariant {I} init⊆I preserve = Reach-least FI⊆I
    where
      FI⊆I : F I ⊆ I
      FI⊆I (inj₁ i)              = init⊆I i
      FI⊆I (inj₂ (_ , is , st))  = preserve is st
```

As an example, consider a counter that starts at 0 and adds 2 at each step. Its reachable states
are all even, and the proof consists of checking the two conditions of an inductive invariant:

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

The same pattern — define a monotone operator, take its least fixed point, reason by Park
induction — underlies operational semantics given by inference rules, the semantics of loops,
dataflow analyses and abstract interpretation (Cousot and Cousot), and type systems defined by
typing rules.

## Part II — The Banach fixed-point theorem

### Metric spaces and contractions

A **metric space** $$(X, d)$$ is a set with a distance $$d : X \times X \to \mathbb{R}_{\ge 0}$$
such that $$d(x, y) = 0$$ exactly when $$x = y$$, $$d(x, y) = d(y, x)$$, and the triangle
inequality $$d(x, z) \le d(x, y) + d(y, z)$$ holds. A sequence $$(x_n)$$ is a **Cauchy sequence**
when its terms get arbitrarily close to each other: for every $$\varepsilon > 0$$ there is an
$$N$$ such that $$d(x_m, x_n) < \varepsilon$$ for all $$m, n \ge N$$. The space is **complete**
when every Cauchy sequence converges. The real numbers are complete; the rational numbers are not.

A function $$f : X \to X$$ is a **contraction** when there is a constant $$0 \le q < 1$$ such that

$$
d(f(x), f(y)) \le q \, d(x, y) \quad \text{for all } x, y \in X.
$$

A contraction brings every pair of points closer together by at least the factor $$q$$.

### The theorem and its proof

> **Theorem (Banach, 1922).** Let $$(X, d)$$ be a non-empty complete metric space and
> $$f : X \to X$$ a contraction with constant $$q$$. Then $$f$$ has **exactly one** fixed point
> $$x^*$$. Moreover, for any starting point $$x_0$$, the sequence $$x_{n+1} = f(x_n)$$ converges
> to $$x^*$$, and
> $$d(x_n, x^*) \le \dfrac{q^n}{1 - q}\, d(x_0, x_1)$$.

_Proof._ Fix $$x_0 \in X$$ (the space is non-empty) and let $$x_{n+1} = f(x_n)$$. By induction on
$$n$$, using the contraction property,
$$d(x_{n+1}, x_n) \le q^n \, d(x_1, x_0)$$. Then, by the triangle inequality and the sum of a
geometric series,

$$
d(x_n, x_{n+k}) \le \sum_{j=n}^{n+k-1} d(x_j, x_{j+1}) \le \sum_{j=n}^{\infty} q^j \, d(x_0, x_1)
= \frac{q^n}{1 - q}\, d(x_0, x_1).
$$

Since $$q^n \to 0$$, the sequence is Cauchy, and by completeness it converges to some $$x^*$$. A
contraction is continuous, so $$f(x^*) = f(\lim x_n) = \lim x_{n+1} = x^*$$: the limit is a fixed
point. If $$y^*$$ is another fixed point, then
$$d(x^*, y^*) = d(f(x^*), f(y^*)) \le q \, d(x^*, y^*)$$, and since $$q < 1$$ this forces
$$d(x^*, y^*) = 0$$, that is, $$x^* = y^*$$. Finally, letting $$k \to \infty$$ in the estimate
above gives the error bound. $$\square$$

Compared with Knaster–Tarski, Banach's theorem gives more and asks for more. It requires a metric
structure and a strong hypothesis on $$f$$, but it gives _uniqueness_, an _algorithm_ (iterate
$$f$$ from anywhere) and a _convergence rate_.

A classic example: the equation $$x = \cos x$$ has exactly one solution in $$[0, 1]$$. The cosine
maps $$[0, 1]$$ into $$[\cos 1, 1] \subseteq [0, 1]$$, and by the mean value theorem
$$\lvert \cos x - \cos y \rvert \le \sin(1) \lvert x - y \rvert$$ on this interval, with
$$\sin 1 \approx 0.84 < 1$$. Iterating the cosine from any point of the interval (press the
`cos` key of a calculator, in radians, repeatedly) converges to $$x^* \approx 0.739085$$. The same argument,
applied to an integral operator, proves the Picard–Lindelöf theorem on existence and uniqueness of
solutions of ordinary differential equations; and in computer science, the Bellman operator of a
Markov decision process with discount factor $$\gamma < 1$$ is a $$\gamma$$-contraction, which is
why value iteration converges.

### Formalization in Agda: the space of streams

Formalizing Banach's theorem for the real numbers requires a substantial theory of real analysis,
which Agda's standard library does not provide. Fortunately, the theorem has a very natural
instance in computer science, where everything can be stated with natural numbers.

Consider **streams** (infinite sequences) over a set $$A$$, represented as functions from positions
to elements. The distance between two streams is
$$d(xs, ys) = 2^{-n}$$, where $$n$$ is the first position at which they differ (and $$0$$ when they
are equal): streams are close when they agree on a long prefix. This is a complete metric space —
in fact an _ultrametric_ space, where $$d(x, z) \le \max(d(x, y), d(y, z))$$. Instead of computing
distances, we work with the relation "agree on the first $$n$$ positions", which says exactly
that $$d(xs, ys) \le 2^{-n}$$:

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

A contraction with constant $$\tfrac{1}{2}$$ is then a function that _gains one position of
agreement_: if the inputs agree up to $$n$$, the outputs agree up to $$n + 1$$.

```haskell
  -- f is a contraction with constant 1/2: it gains one position of agreement.
  Contractive : (Stream A → Stream A) → Set
  Contractive f = ∀ {n xs ys} → xs ≈[ n ] ys → f xs ≈[ suc n ] f ys
```

The proof follows Banach's argument step by step. The iteration starts from a constant stream —
here is where the hypothesis that the space is non-empty is needed, in the form of an element
`a₀ : A`. The estimate $$d(x_n, x_{n+k}) \le q^n d(x_0, x_1)/(1-q)$$ becomes the statement that
`iter n` and `iter (n + k)` agree up to $$n$$, proved by a simple induction:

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

In this space, completeness has a concrete form: the limit of the Cauchy sequence can be read off
position by position, because position `i` no longer changes after iteration `i + 1`. Then we
prove that the limit is close to every iterate:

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

Existence and uniqueness follow the proof on paper. For existence, `fix` agrees with `iter i` up to
`i`, so `f fix` agrees with `f (iter i) = iter (suc i)` up to `i + 1`, and at position `i` this is
`fix i` by definition. For uniqueness, the argument "$$d(x^*, y^*) \le q\, d(x^*, y^*)$$ implies
$$d(x^*, y^*) = 0$$" becomes an induction showing that two fixed points agree on the first
$$n$$ positions for every $$n$$:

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

### Application: guarded definitions and the unique fixed-point principle

Equations between streams are a common way of defining them. For instance,

$$
xs = 1 :: \mathit{map}\,(2 \times)\, xs
$$

defines the stream $$1, 2, 4, 8, \ldots$$ The right-hand side is a function of $$xs$$, and the
equation asks for a fixed point of it. Why does this equation have a solution — and only one? The
function produces the first element (`1`) _before_ looking at its argument: it is **guarded**. As a
consequence, if two inputs agree on $$n$$ positions, the outputs agree on $$n + 1$$: guarded
functions are contractions of the stream metric. Banach's theorem then says that every guarded
equation defines a unique stream.

Uniqueness also gives a convenient proof principle: **to show that a stream equals the solution of
a guarded equation, show that it satisfies the same equation.** In Agda:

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

The proof that `fix` is the stream of powers of two did not require any induction on positions: it
was enough to check that $$i \mapsto 2^i$$ satisfies the defining equation, which holds by
computation. Without guardedness, uniqueness fails: every stream is a fixed point of the identity
function, which is not a contraction.

This connection between guarded recursion and contractions is the basis of the metric semantics of
recursive types and processes, and of the _later_ modality of Nakano and of guarded type theory,
which make the "one more step of agreement" reasoning available directly in the type system.

## Conclusion

The two theorems are two answers to the same question, _when does $$x = f(x)$$ have a solution?_,
and each comes with its own proof principle:

|                 | Knaster–Tarski                 | Banach                            |
| --------------- | ------------------------------ | --------------------------------- |
| Structure       | complete lattice               | non-empty complete metric space   |
| Hypothesis      | $$f$$ monotone                 | $$f$$ a contraction               |
| Conclusion      | least and greatest fixed point | unique fixed point                |
| Construction    | meet of the pre-fixed points   | limit of the iterates             |
| Proof principle | Park induction                 | uniqueness of solutions           |
| In Agda         | inductive types                | guarded (contractive) definitions |

The formalizations also showed something the paper proofs hide: the subset lattice needs
impredicativity, which is one of the reasons why proof assistants such as Agda take inductive
types as primitive instead of defining them as least fixed points.

## References

- B. Knaster. _Un théorème sur les fonctions d'ensembles_. Annales de la Société Polonaise de
  Mathématique 6, 1928.
- A. Tarski. _A lattice-theoretical fixpoint theorem and its applications_. Pacific Journal of
  Mathematics 5(2), 1955.
- S. Banach. _Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales_. Fundamenta Mathematicae 3, 1922.
- P. Cousot and R. Cousot. _Constructive versions of Tarski's fixed point theorems_. Pacific
  Journal of Mathematics 82(1), 1979.
- B. A. Davey and H. A. Priestley. _Introduction to Lattices and Order_. 2nd edition, Cambridge
  University Press, 2002.
- H. Nakano. _A modality for recursion_. LICS, 2000.
- L. Birkedal, R. E. Møgelberg, J. Schwinghammer and K. Støvring. _First steps in synthetic
  guarded domain theory: step-indexing in the topos of trees_. Logical Methods in Computer
  Science 8(4), 2012.
