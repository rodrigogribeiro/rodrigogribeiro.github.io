------------------------------------------------------------------------
-- Classical logic
--
-- The book works in classical mathematics.  Chapters 1–4 of this
-- formalization are constructive (they use --safe), but some results of
-- Chapter 5 (e.g. that any two real numbers are comparable, or that a
-- bounded set of reals has a supremum) and of Section 6.3 depend on the
-- law of excluded middle.  It is postulated here, and only here; this is
-- the only module of the development that does not use --safe.
--
-- Note: the postulate is stated for every type, not only for
-- propositions.  Applied to a type of the form Σ A P, it yields an
-- element of A when one exists, so it also provides a (global) form of
-- choice.  This is consistent with Agda's type theory (it holds in the
-- standard set-theoretic model) and is what classical mathematics, as
-- in the book, takes for granted.
------------------------------------------------------------------------

module Classical where

open import Level using (Level)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)

postulate
  excluded-middle : ∀ {ℓ} (A : Set ℓ) → A ⊎ ¬ A

private
  variable
    a b : Level

-- Every proposition is decidable.
decide : (A : Set a) → Dec A
decide A with excluded-middle A
... | inj₁ x  = yes x
... | inj₂ ¬x = no ¬x

-- Double negation elimination.
¬¬-elim : {A : Set a} → ¬ ¬ A → A
¬¬-elim {A = A} ¬¬x with excluded-middle A
... | inj₁ x  = x
... | inj₂ ¬x = ⊥-elim (¬¬x ¬x)

-- If not every element has a property, some element lacks it.
¬∀⇒∃¬ : {A : Set a} {P : A → Set b} → ¬ (∀ x → P x) → ∃ λ x → ¬ P x
¬∀⇒∃¬ {A = A} {P = P} ¬∀ with excluded-middle (∃ λ x → ¬ P x)
... | inj₁ e  = e
... | inj₂ ¬e = ⊥-elim (¬∀ λ x → ¬¬-elim λ ¬px → ¬e (x , ¬px))
