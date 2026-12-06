{-# OPTIONS --safe #-}
module Reachability where

open import Level using (Level)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (Σ; _×_; _,_)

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

  -- Reachable states, as an inductive family.
  data Reach : Pred where
    init : ∀ {s}    → Init s → Reach s
    step : ∀ {s′ s} → Reach s′ → Step s′ s → Reach s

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

  -- The invariant principle: an inductive invariant contains every reachable state.
  invariant : ∀ {I : Pred} → Init ⊆ I → (∀ {s s′} → I s → Step s s′ → I s′) → Reach ⊆ I
  invariant {I} init⊆I preserve = Reach-least FI⊆I
    where
      FI⊆I : F I ⊆ I
      FI⊆I (inj₁ i)              = init⊆I i
      FI⊆I (inj₂ (_ , is , st))  = preserve is st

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
