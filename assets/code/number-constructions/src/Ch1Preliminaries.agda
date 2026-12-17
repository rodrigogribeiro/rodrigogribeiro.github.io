------------------------------------------------------------------------
-- Chapter 1 — Preliminaries
--
--   1.1 Historical notes   (no formal content; see the comment below)
--   1.2 Equivalence relations
--
-- Section 1.1 tells the history of the number systems; it has no
-- definitions or theorems to formalize.  Section 1.2 introduces the tool
-- used in every later construction: equivalence relations, equivalence
-- classes and quotient sets.
--
-- Agda has no built-in quotient types, so a quotient A/~ is represented
-- as a *setoid*: the carrier A together with ~ used as its equality.
-- Defining a function on A/~ then amounts to defining a function on A
-- that sends related elements to related elements ("well-defined on
-- classes"), which is exactly what the book checks for every operation
-- on ℤ, ℚ and ℝ.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Ch1Preliminaries where

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  variable
    a ℓ : Level

------------------------------------------------------------------------
-- Relations and their properties

Rel : Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

module _ {A : Set a} (_~_ : Rel A ℓ) where

  Reflexive : Set (a ⊔ ℓ)
  Reflexive = ∀ {x} → x ~ x

  Symmetric : Set (a ⊔ ℓ)
  Symmetric = ∀ {x y} → x ~ y → y ~ x

  Transitive : Set (a ⊔ ℓ)
  Transitive = ∀ {x y z} → x ~ y → y ~ z → x ~ z

record IsEquivalence {A : Set a} (_~_ : Rel A ℓ) : Set (a ⊔ ℓ) where
  field
    refl~  : Reflexive _~_
    sym~   : Symmetric _~_
    trans~ : Transitive _~_

-- A set equipped with an equivalence relation: the representation of a
-- quotient set A/~ used throughout the formalization.
record Setoid (a ℓ : Level) : Set (lsuc (a ⊔ ℓ)) where
  infix 4 _≈_
  field
    Carrier       : Set a
    _≈_           : Rel Carrier ℓ
    isEquivalence : IsEquivalence _≈_
  open IsEquivalence isEquivalence public

------------------------------------------------------------------------
-- Subsets and equivalence classes

-- A subset of A is a predicate on A.
Subset : Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Subset A ℓ = A → Set ℓ

module _ {A : Set a} where

  _∈_ : A → Subset A ℓ → Set ℓ
  x ∈ P = P x

  _⊆_ : Subset A ℓ → Subset A ℓ → Set (a ⊔ ℓ)
  P ⊆ Q = ∀ {x} → P x → Q x

  -- Two subsets are equal when they have the same elements.
  _≐_ : Subset A ℓ → Subset A ℓ → Set (a ⊔ ℓ)
  P ≐ Q = P ⊆ Q × Q ⊆ P

  Disjoint : Subset A ℓ → Subset A ℓ → Set (a ⊔ ℓ)
  Disjoint P Q = ∀ {x} → P x → Q x → ⊥

module EquivalenceClasses {A : Set a} {_~_ : Rel A ℓ} (eq : IsEquivalence _~_) where
  open IsEquivalence eq

  -- The equivalence class of x: all elements related to x.
  [_] : A → Subset A ℓ
  [ x ] = λ y → x ~ y

  -- Every element belongs to its own class.
  x∈[x] : ∀ x → x ∈ [ x ]
  x∈[x] x = refl~

  -- Two classes are equal exactly when their representatives are related.
  [x]≐[y]⇒x~y : ∀ {x y} → [ x ] ≐ [ y ] → x ~ y
  [x]≐[y]⇒x~y (_ , y⊆x) = y⊆x refl~

  x~y⇒[x]≐[y] : ∀ {x y} → x ~ y → [ x ] ≐ [ y ]
  x~y⇒[x]≐[y] x~y = (λ x~z → trans~ (sym~ x~y) x~z) , (λ y~z → trans~ x~y y~z)

  -- Two classes are either equal or disjoint.  (Without excluded middle
  -- we state it as: if two classes share an element, they are equal.)
  overlap⇒equal : ∀ {x y z} → z ∈ [ x ] → z ∈ [ y ] → [ x ] ≐ [ y ]
  overlap⇒equal x~z y~z = x~y⇒[x]≐[y] (trans~ x~z (sym~ y~z))

  not-related⇒disjoint : ∀ {x y} → ¬ (x ~ y) → Disjoint [ x ] [ y ]
  not-related⇒disjoint ¬x~y x~z y~z = ¬x~y (trans~ x~z (sym~ y~z))

  -- The classes cover A: every element lies in some class.
  covered : ∀ y → ∃[ x ] (y ∈ [ x ])
  covered y = y , refl~

------------------------------------------------------------------------
-- Partitions and equivalence relations

-- A partition of A: a family of non-empty blocks, indexed by some set I,
-- that cover A and are pairwise disjoint or equal.
record Partition (A : Set a) (ℓ : Level) : Set (lsuc a ⊔ lsuc ℓ) where
  field
    Index    : Set a
    Block    : Index → Subset A ℓ
    nonempty : ∀ i → ∃[ x ] (x ∈ Block i)
    cover    : ∀ x → ∃[ i ] (x ∈ Block i)
    -- blocks that share an element are the same block
    same-block : ∀ {i j x} → x ∈ Block i → x ∈ Block j → Block i ≐ Block j

  -- The relation "lie in a common block".
  _∼_ : Rel A (a ⊔ ℓ)
  x ∼ y = ∃[ i ] (x ∈ Block i × y ∈ Block i)

  -- ... is an equivalence relation.
  ∼-isEquivalence : IsEquivalence _∼_
  ∼-isEquivalence = record
    { refl~  = λ {x} → let (i , x∈i) = cover x in i , x∈i , x∈i
    ; sym~   = λ { (i , x∈i , y∈i) → i , y∈i , x∈i }
    ; trans~ = λ { (i , x∈i , y∈i) (j , y∈j , z∈j) →
                     i , x∈i , proj₂ (same-block y∈i y∈j) z∈j }
    }

-- Conversely, the classes of an equivalence relation form a partition.
classesPartition : {A : Set a} {_~_ : Rel A a} → IsEquivalence _~_ → Partition A a
classesPartition {A = A} eq = record
  { Index    = A
  ; Block    = [_]
  ; nonempty = λ x → x , x∈[x] x
  ; cover    = covered
  ; same-block = overlap⇒equal
  }
  where open EquivalenceClasses eq

-- The equivalence relation of the partition by classes is the original one.
module _ {A : Set a} {_~_ : Rel A a} (eq : IsEquivalence _~_) where
  open IsEquivalence eq
  open Partition (classesPartition eq) using (_∼_)

  ∼⇒~ : ∀ {x y} → x ∼ y → x ~ y
  ∼⇒~ (z , z~x , z~y) = trans~ (sym~ z~x) z~y

  ~⇒∼ : ∀ {x y} → x ~ y → x ∼ y
  ~⇒∼ {x} x~y = x , refl~ , x~y

------------------------------------------------------------------------
-- Functions on quotient sets

module _ {a₁ ℓ₁ a₂ ℓ₂} (S : Setoid a₁ ℓ₁) (T : Setoid a₂ ℓ₂) where
  open Setoid S renaming (Carrier to A; _≈_ to _≈₁_)
  open Setoid T renaming (Carrier to B; _≈_ to _≈₂_)

  -- A function A → B induces a function A/≈₁ → B/≈₂ exactly when it is
  -- compatible with the relations ("well defined on classes").
  Compatible : (A → B) → Set (a₁ ⊔ ℓ₁ ⊔ ℓ₂)
  Compatible f = ∀ {x y} → x ≈₁ y → f x ≈₂ f y

  -- Functions between quotient sets.
  record _⟶_ : Set (a₁ ⊔ a₂ ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      fun  : A → B
      cong : Compatible fun

-- Binary operations on a quotient: compatible in each argument.
module _ {a ℓ} (S : Setoid a ℓ) where
  open Setoid S renaming (Carrier to A)

  Compatible₂ : (A → A → A) → Set (a ⊔ ℓ)
  Compatible₂ _∙_ = ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x ∙ y) ≈ (x′ ∙ y′)

------------------------------------------------------------------------
-- Equality as an equivalence relation: the trivial quotient.

≡-isEquivalence : {A : Set a} → IsEquivalence {A = A} _≡_
≡-isEquivalence = record
  { refl~  = refl
  ; sym~   = λ { refl → refl }
  ; trans~ = λ { refl refl → refl }
  }
