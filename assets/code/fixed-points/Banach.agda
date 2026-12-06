{-# OPTIONS --safe #-}
module Banach where

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _<_; _*_; _^_; s≤s)
open import Data.Nat.Properties using (n<1+n; m+[n∸m]≡n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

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

  -- f is a contraction with constant 1/2: it gains one position of agreement.
  Contractive : (Stream A → Stream A) → Set
  Contractive f = ∀ {n xs ys} → xs ≈[ n ] ys → f xs ≈[ suc n ] f ys

  module Banach (f : Stream A → Stream A) (contr : Contractive f) (a₀ : A) where

    -- The Picard iteration, starting from the constant stream a₀.
    iter : ℕ → Stream A
    iter zero    = λ _ → a₀
    iter (suc n) = f (iter n)

    -- The iterates form a Cauchy sequence: iter n and iter (n + k) agree up to n.
    cauchy : ∀ n k → iter n ≈[ n ] iter (n + k)
    cauchy zero    k = ≈-zero
    cauchy (suc n) k = contr (cauchy n k)

    -- The limit: position i is already stable at iteration i + 1.
    fix : Stream A
    fix i = iter (suc i) i

    -- The limit agrees with iter n on the first n positions.
    fix≈iter : ∀ n → fix ≈[ n ] iter n
    fix≈iter n i i<n =
      subst (λ m → iter (suc i) i ≡ iter m i)
            (m+[n∸m]≡n i<n)
            (cauchy (suc i) (n ∸ suc i) i (n<1+n i))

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
