{-# OPTIONS --safe #-}
module KnasterTarski where

open import Level using (Level; _⊔_; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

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
