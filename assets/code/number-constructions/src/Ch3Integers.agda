------------------------------------------------------------------------
-- Chapter 3 — Integers
--
--   3.1 Construction of the set of integers
--   3.2 Operations on ℤ
--       3.2.1 Addition of integers
--       3.2.2 Multiplication of integers
--   3.3 The order relation on ℤ
--   3.4 Countable sets and the Continuum Hypothesis
--
-- An integer is an equivalence class of pairs of natural numbers: the
-- pair (a , b) stands for "a − b", and (a , b) ~ (c , d) when
-- a + d = c + b.  Following Chapter 1, the quotient ℤ = (ℕ × ℕ)/~ is
-- represented as a setoid: integers are pairs, and _≈_ is their equality.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Ch3Integers where

open import Level using (0ℓ)
import Level
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Data.Bool using (Bool; true; false; not)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
import Relation.Binary.Bundles as B
import Relation.Binary.Reasoning.Setoid

open import Ch1Preliminaries using (IsEquivalence; Setoid; Compatible₂)
import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
open N.ℕ-Solver using (solve; _:+_; _:*_; _:=_)

------------------------------------------------------------------------
-- 3.1 Construction of the set of integers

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

≈-refl : ∀ {x} → x ≈ x
≈-refl = ≈ᶻ refl

≈-reflexive : ∀ {x y} → x ≡ y → x ≈ y
≈-reflexive refl = ≈-refl

≈-sym : ∀ {x y} → x ≈ y → y ≈ x
≈-sym (≈ᶻ p) = ≈ᶻ (sym p)

≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {a ⊖ b} {c ⊖ d} {e ⊖ f} (≈ᶻ p) (≈ᶻ q) = ≈ᶻ (N.+-cancelʳ (c N.+ d) (begin
  (a N.+ f) N.+ (c N.+ d)   ≡⟨ solve #4 (λ a f c d → (a :+ f) :+ (c :+ d) := (a :+ d) :+ (c :+ f)) refl a f c d ⟩
  (a N.+ d) N.+ (c N.+ f)   ≡⟨ cong₂ N._+_ p q ⟩
  (c N.+ b) N.+ (e N.+ d)   ≡⟨ solve #4 (λ c b e d → (c :+ b) :+ (e :+ d) := (e :+ b) :+ (c :+ d)) refl c b e d ⟩
  (e N.+ b) N.+ (c N.+ d)   ∎))
  where open ≡-Reasoning

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record { refl~ = ≈-refl ; sym~ = ≈-sym ; trans~ = ≈-trans }

-- ℤ as a quotient set (Chapter 1's notion of setoid) ...
ℤ-setoid : Setoid 0ℓ 0ℓ
ℤ-setoid = record { Carrier = ℤ ; _≈_ = _≈_ ; isEquivalence = ≈-isEquivalence }

-- ... and in the standard library's format, for equational reasoning.
ℤ-setoidᴮ : B.Setoid 0ℓ 0ℓ
ℤ-setoidᴮ = record
  { Carrier = ℤ ; _≈_ = _≈_
  ; isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans } }

module ≈-Reasoning = Relation.Binary.Reasoning.Setoid ℤ-setoidᴮ

-- Equality of integers is decidable.
_≟_ : (x y : ℤ) → Dec (x ≈ y)
(a ⊖ b) ≟ (c ⊖ d) with (a N.+ d) N.≟ (c N.+ b)
... | yes p = yes (≈ᶻ p)
... | no ¬p = no λ { (≈ᶻ p) → ¬p p }

-- The embedding of ℕ and some notable integers.
infix 8 ⁺_
⁺_ : ℕ → ℤ               -- n as the class of (n , 0)
⁺ n = n ⊖ 0

-[_] : ℕ → ℤ             -- −n as the class of (0 , n)
-[ n ] = 0 ⊖ n

0ℤ 1ℤ : ℤ
0ℤ = ⁺ 0
1ℤ = ⁺ 1

-- Every class has a representative of the form (n , 0) or (0 , n + 1):
-- every integer is a natural number or the negative of a positive one.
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

------------------------------------------------------------------------
-- 3.2 Operations on ℤ

infixl 6 _+_ _-_
infixl 7 _*_
infix  8 -_

-- The operations are *opaque*: outside the proofs below, which unfold
-- them explicitly, integers are manipulated only through these lemmas.
-- This keeps type checking fast in the later chapters.
opaque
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

opaque
  unfolding _+_ -_ _*_

  -- The operations are well defined on classes.
  +-cong : Compatible₂ ℤ-setoid _+_
  +-cong {a ⊖ b} {a′ ⊖ b′} {c ⊖ d} {c′ ⊖ d′} (≈ᶻ p) (≈ᶻ q) = ≈ᶻ (begin
    (a N.+ c) N.+ (b′ N.+ d′)   ≡⟨ solve #4 (λ a c b′ d′ → (a :+ c) :+ (b′ :+ d′) := (a :+ b′) :+ (c :+ d′)) refl a c b′ d′ ⟩
    (a N.+ b′) N.+ (c N.+ d′)   ≡⟨ cong₂ N._+_ p q ⟩
    (a′ N.+ b) N.+ (c′ N.+ d)   ≡⟨ solve #4 (λ a′ b c′ d → (a′ :+ b) :+ (c′ :+ d) := (a′ :+ c′) :+ (b :+ d)) refl a′ b c′ d ⟩
    (a′ N.+ c′) N.+ (b N.+ d)   ∎)
    where open ≡-Reasoning

  -‿cong : ∀ {x y} → x ≈ y → - x ≈ - y
  -‿cong {a ⊖ b} {c ⊖ d} (≈ᶻ p) = ≈ᶻ (begin
    b N.+ c   ≡⟨ N.+-comm b c ⟩
    c N.+ b   ≡⟨ sym p ⟩
    a N.+ d   ≡⟨ N.+-comm a d ⟩
    d N.+ a   ∎)
    where open ≡-Reasoning

  *-comm : ∀ x y → x * y ≈ y * x
  *-comm (a ⊖ b) (c ⊖ d) = ≈ᶻ (solve #4
    (λ a b c d → (a :* c :+ b :* d) :+ (c :* b :+ d :* a) := (c :* a :+ d :* b) :+ (a :* d :+ b :* c))
    refl a b c d)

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

  *-cong : Compatible₂ ℤ-setoid _*_
  *-cong {x} {x′} {y} {y′} p q = begin
    x * y     ≈⟨ *-congʳ y p ⟩
    x′ * y    ≈⟨ *-comm x′ y ⟩
    y * x′    ≈⟨ *-congʳ x′ q ⟩
    y′ * x′   ≈⟨ *-comm y′ x′ ⟩
    x′ * y′   ∎
    where open ≈-Reasoning

  ------------------------------------------------------------------------
  -- The algebraic laws: ℤ is a commutative ring.
  -- Each law is an identity between natural numbers, checked by the solver.

  +-assoc : ∀ x y z → (x + y) + z ≈ x + (y + z)
  +-assoc (a ⊖ b) (c ⊖ d) (e ⊖ f) = ≈ᶻ (solve #6
    (λ a b c d e f → ((a :+ c) :+ e) :+ (b :+ (d :+ f)) := (a :+ (c :+ e)) :+ ((b :+ d) :+ f))
    refl a b c d e f)

  +-comm : ∀ x y → x + y ≈ y + x
  +-comm (a ⊖ b) (c ⊖ d) = ≈ᶻ (solve #4
    (λ a b c d → (a :+ c) :+ (d :+ b) := (c :+ a) :+ (b :+ d)) refl a b c d)

  +-identityˡ : ∀ x → 0ℤ + x ≈ x
  +-identityˡ (a ⊖ b) = ≈-refl

  +-identityʳ : ∀ x → x + 0ℤ ≈ x
  +-identityʳ x = ≈-trans (+-comm x 0ℤ) (+-identityˡ x)

  +-inverseˡ : ∀ x → (- x) + x ≈ 0ℤ
  +-inverseˡ (a ⊖ b) = ≈ᶻ (trans (N.+-identityʳ (b N.+ a)) (N.+-comm b a))

  +-inverseʳ : ∀ x → x + (- x) ≈ 0ℤ
  +-inverseʳ x = ≈-trans (+-comm x (- x)) (+-inverseˡ x)

  *-assoc : ∀ x y z → (x * y) * z ≈ x * (y * z)
  *-assoc (a ⊖ b) (c ⊖ d) (e ⊖ f) = ≈ᶻ (solve #6
    (λ a b c d e f →
       ((a :* c :+ b :* d) :* e :+ (a :* d :+ b :* c) :* f)
         :+ (a :* (c :* f :+ d :* e) :+ b :* (c :* e :+ d :* f))
       := (a :* (c :* e :+ d :* f) :+ b :* (c :* f :+ d :* e))
         :+ ((a :* c :+ b :* d) :* f :+ (a :* d :+ b :* c) :* e))
    refl a b c d e f)

  *-identityˡ : ∀ x → 1ℤ * x ≈ x
  *-identityˡ (a ⊖ b) = ≈ᶻ (begin
    (a N.+ 0 N.+ 0) N.+ b   ≡⟨ cong (N._+ b) (trans (N.+-identityʳ _) (N.+-identityʳ a)) ⟩
    a N.+ b                 ≡⟨ cong (a N.+_) (sym (trans (N.+-identityʳ _) (N.+-identityʳ b))) ⟩
    a N.+ (b N.+ 0 N.+ 0)   ∎)
    where open ≡-Reasoning

  *-identityʳ : ∀ x → x * 1ℤ ≈ x
  *-identityʳ x = ≈-trans (*-comm x 1ℤ) (*-identityˡ x)

  *-distribˡ-+ : ∀ x y z → x * (y + z) ≈ x * y + x * z
  *-distribˡ-+ (a ⊖ b) (c ⊖ d) (e ⊖ f) = ≈ᶻ (solve #6
    (λ a b c d e f →
       (a :* (c :+ e) :+ b :* (d :+ f)) :+ ((a :* d :+ b :* c) :+ (a :* f :+ b :* e))
       := ((a :* c :+ b :* d) :+ (a :* e :+ b :* f)) :+ (a :* (d :+ f) :+ b :* (c :+ e)))
    refl a b c d e f)

  *-distribʳ-+ : ∀ x y z → (y + z) * x ≈ y * x + z * x
  *-distribʳ-+ x y z = begin
    (y + z) * x     ≈⟨ *-comm (y + z) x ⟩
    x * (y + z)     ≈⟨ *-distribˡ-+ x y z ⟩
    x * y + x * z   ≈⟨ +-cong (*-comm x y) (*-comm x z) ⟩
    y * x + z * x   ∎
    where open ≈-Reasoning

  *-zeroˡ : ∀ x → 0ℤ * x ≈ 0ℤ
  *-zeroˡ (a ⊖ b) = ≈-refl

  *-zeroʳ : ∀ x → x * 0ℤ ≈ 0ℤ
  *-zeroʳ x = ≈-trans (*-comm x 0ℤ) (*-zeroˡ x)

------------------------------------------------------------------------
-- ℤ as a commutative ring of the standard library, and its ring solver.

module Ring where
  open import Algebra.Bundles using (CommutativeRing)
  open import Algebra.Structures {A = ℤ} _≈_ using (IsCommutativeRing)

  ℤ-commutativeRing : CommutativeRing 0ℓ 0ℓ
  ℤ-commutativeRing = record
    { Carrier = ℤ ; _≈_ = _≈_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℤ ; 1# = 1ℤ
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record
                  { isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans }
                  ; ∙-cong = +-cong }
                ; assoc = +-assoc }
              ; identity = +-identityˡ , +-identityʳ }
            ; inverse = +-inverseˡ , +-inverseʳ
            ; ⁻¹-cong = -‿cong }
          ; comm = +-comm }
        ; *-cong = *-cong
        ; *-assoc = *-assoc
        ; *-identity = *-identityˡ , *-identityʳ
        ; distrib = *-distribˡ-+ , *-distribʳ-+ }
      ; *-comm = *-comm } }

-- The ring solver needs to *compute* with the coefficients of the
-- polynomials it normalises.  Since the operations above are opaque, the
-- coefficients use transparent copies of them; the identity function is
-- a ring homomorphism from the copies to the (opaque) operations.
module Coefficients where
  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix  8 -ᶜ_

  _+ᶜ_ : ℤ → ℤ → ℤ
  (a ⊖ b) +ᶜ (c ⊖ d) = (a N.+ c) ⊖ (b N.+ d)

  -ᶜ_ : ℤ → ℤ
  -ᶜ (a ⊖ b) = b ⊖ a

  _*ᶜ_ : ℤ → ℤ → ℤ
  (a ⊖ b) *ᶜ (c ⊖ d) = (a N.* c N.+ b N.* d) ⊖ (a N.* d N.+ b N.* c)

  open import Algebra.Bundles.Raw using (RawRing)
  rawRing : RawRing 0ℓ 0ℓ
  rawRing = record { Carrier = ℤ ; _≈_ = _≈_ ; _+_ = _+ᶜ_ ; _*_ = _*ᶜ_ ; -_ = -ᶜ_ ; 0# = 0ℤ ; 1# = 1ℤ }

open Coefficients using (_+ᶜ_; _*ᶜ_; -ᶜ_)

opaque
  unfolding _+_ -_ _*_

  +ᶜ≈+ : ∀ x y → x +ᶜ y ≈ x + y
  +ᶜ≈+ (a ⊖ b) (c ⊖ d) = ≈-refl

  *ᶜ≈* : ∀ x y → x *ᶜ y ≈ x * y
  *ᶜ≈* (a ⊖ b) (c ⊖ d) = ≈-refl

  -ᶜ≈- : ∀ x → -ᶜ x ≈ - x
  -ᶜ≈- (a ⊖ b) = ≈-refl

open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (AlmostCommutativeRing; fromCommutativeRing; _-Raw-AlmostCommutative⟶_)
import Algebra.Solver.Ring as RingSolver
open import Relation.Binary.Consequences using (dec⇒weaklyDec)

ℤ-almostCommutativeRing : AlmostCommutativeRing 0ℓ 0ℓ
ℤ-almostCommutativeRing = fromCommutativeRing Ring.ℤ-commutativeRing

-- The identity, from the transparent coefficients to the opaque ring.
coefficients⟶ℤ : Coefficients.rawRing -Raw-AlmostCommutative⟶ ℤ-almostCommutativeRing
coefficients⟶ℤ = record
  { ⟦_⟧ = λ x → x
  ; +-homo = +ᶜ≈+ ; *-homo = *ᶜ≈* ; -‿homo = -ᶜ≈-
  ; 0-homo = ≈-refl ; 1-homo = ≈-refl }

-- The solver for equations between polynomials over ℤ (used heavily in
-- Chapter 4).
module ℤ-Solver = RingSolver Coefficients.rawRing ℤ-almostCommutativeRing coefficients⟶ℤ
                             (dec⇒weaklyDec _≟_)

-- In this module the ℕ solver owns the names solve, _:+_ …; the ℤ solver
-- is used with renamed operators.
open ℤ-Solver using () renaming
  (solve to solveℤ; _:+_ to _⊕_; _:*_ to _⊛_; :-_ to ⊝_; _:-_ to _⊖′_; _:=_ to _≐_)

------------------------------------------------------------------------
-- Integral domain: ℤ has no zero divisors.

opaque
  unfolding _+_ -_ _*_

  private
    ⊖≈0 : ∀ {p q} → (p ⊖ q) ≈ 0ℤ → p ≡ q
    ⊖≈0 {p} (≈ᶻ e) = trans (sym (N.+-identityʳ p)) e

    m*sn≢0 : ∀ m n → suc m N.* suc n ≢ 0
    m*sn≢0 m n ()

  *-zero-divisors : ∀ x y → x * y ≈ 0ℤ → x ≈ 0ℤ ⊎ y ≈ 0ℤ
  *-zero-divisors x y xy≈0 with sign x | sign y
  ... | nonneg n px | nonneg m py with N.*-zero-inv n m (lemma (⊖≈0 (prod px py)))
    where
      prod : x ≈ ⁺ n → y ≈ ⁺ m → ⁺ n * ⁺ m ≈ 0ℤ
      prod px py = ≈-trans (≈-sym (*-cong px py)) xy≈0
      lemma : n N.* m N.+ 0 ≡ n N.* 0 N.+ 0 → n N.* m ≡ 0
      lemma e = trans (sym (N.+-identityʳ _)) (trans e (trans (N.+-identityʳ _) (N.*-zeroʳ n)))
  ...   | inj₁ refl = inj₁ px
  ...   | inj₂ refl = inj₂ py
  *-zero-divisors x y xy≈0 | nonneg n px | negsuc m py with N.*-zero-inv n (suc m) (lemma (⊖≈0 prod))
    where
      prod : ⁺ n * -[ suc m ] ≈ 0ℤ
      prod = ≈-trans (≈-sym (*-cong px py)) xy≈0
      lemma : n N.* 0 N.+ 0 ≡ n N.* suc m N.+ 0 → n N.* suc m ≡ 0
      lemma e = trans (sym (N.+-identityʳ _)) (trans (sym e) (trans (N.+-identityʳ _) (N.*-zeroʳ n)))
  ...   | inj₁ refl = inj₁ px
  ...   | inj₂ ()
  *-zero-divisors x y xy≈0 | negsuc n px | nonneg m py with N.*-zero-inv (suc n) m (lemma (⊖≈0 prod))
    where
      prod : -[ suc n ] * ⁺ m ≈ 0ℤ
      prod = ≈-trans (≈-sym (*-cong px py)) xy≈0
      lemma : suc n N.* 0 ≡ suc n N.* m → suc n N.* m ≡ 0
      lemma e = trans (sym e) (N.*-zeroʳ (suc n))
  ...   | inj₁ ()
  ...   | inj₂ refl = inj₂ py
  *-zero-divisors x y xy≈0 | negsuc n px | negsuc m py =
    ⊥-elim (m*sn≢0 n m (trans (⊖≈0 prod) (N.*-zeroʳ (suc n))))
    where
      prod : -[ suc n ] * -[ suc m ] ≈ 0ℤ
      prod = ≈-trans (≈-sym (*-cong px py)) xy≈0

  ------------------------------------------------------------------------
  -- The embedding ℕ → ℤ preserves the operations and is injective.

  ⁺-injective : ∀ {m n} → ⁺ m ≈ ⁺ n → m ≡ n
  ⁺-injective {m} {n} (≈ᶻ e) = trans (sym (N.+-identityʳ m)) (trans e (N.+-identityʳ n))

  ⁺-+ : ∀ m n → ⁺ (m N.+ n) ≈ ⁺ m + ⁺ n
  ⁺-+ m n = ≈-refl

  ⁺-suc : ∀ k → 1ℤ + ⁺ k ≈ ⁺ suc k
  ⁺-suc k = ≈-refl

  -0≈0 : - 0ℤ ≈ 0ℤ
  -0≈0 = ≈-refl

  -⁺≈-[] : ∀ n → - (⁺ n) ≈ -[ n ]
  -⁺≈-[] n = ≈-refl

  ⁺-* : ∀ m n → ⁺ (m N.* n) ≈ ⁺ m * ⁺ n
  ⁺-* m n = ≈ᶻ (begin
    m N.* n N.+ (m N.* 0 N.+ 0)   ≡⟨ cong (λ k → m N.* n N.+ k) (trans (N.+-identityʳ _) (N.*-zeroʳ m)) ⟩
    m N.* n N.+ 0                 ≡⟨ sym (N.+-identityʳ _) ⟩
    m N.* n N.+ 0 N.+ 0           ∎)
    where open ≡-Reasoning

  ⁺≉-[suc] : ∀ {m n} → ¬ (⁺ m ≈ -[ suc n ])
  ⁺≉-[suc] {m} {n} (≈ᶻ e) with trans (sym (N.+-suc m n)) e
  ... | ()

------------------------------------------------------------------------
-- 3.3 The order relation on ℤ
--
-- (a , b) ≤ (c , d)  ⇔  a + d ≤ c + b   (that is, a − b ≤ c − d).

infix 4 _≤_ _<_ _≥_ _>_

record _≤_ (x y : ℤ) : Set where
  constructor ≤ᶻ
  field
    unwrap≤ : pos x N.+ neg y N.≤ pos y N.+ neg x
open _≤_ public

-- x < y  ⇔  x + 1 ≤ y   (again a record, for the sake of inference)
record _<_ (x y : ℤ) : Set where
  constructor <ᶻ
  field
    unwrap< : (x + 1ℤ) ≤ y
open _<_ public

_≥_ _>_ : ℤ → ℤ → Set
x ≥ y = y ≤ x
x > y = y < x

opaque
  unfolding _+_

  -- A convenient characterisation: x ≤ y iff y is x plus a natural number.
  ≤⇒∃ : ∀ {x y} → x ≤ y → ∃[ k ] (y ≈ x + ⁺ k)
  ≤⇒∃ {a ⊖ b} {c ⊖ d} (≤ᶻ (k , e)) = k , ≈ᶻ (begin
    c N.+ (b N.+ 0)       ≡⟨ cong (c N.+_) (N.+-identityʳ b) ⟩
    c N.+ b               ≡⟨ sym e ⟩
    a N.+ d N.+ k         ≡⟨ solve #3 (λ a d k → a :+ d :+ k := (a :+ k) :+ d) refl a d k ⟩
    (a N.+ k) N.+ d       ∎)
    where open ≡-Reasoning

  ∃⇒≤ : ∀ {x y} k → y ≈ x + ⁺ k → x ≤ y
  ∃⇒≤ {a ⊖ b} {c ⊖ d} k (≈ᶻ e) = ≤ᶻ (k , (begin
    a N.+ d N.+ k     ≡⟨ solve #3 (λ a d k → a :+ d :+ k := (a :+ k) :+ d) refl a d k ⟩
    (a N.+ k) N.+ d   ≡⟨ sym e ⟩
    c N.+ (b N.+ 0)   ≡⟨ cong (c N.+_) (N.+-identityʳ b) ⟩
    c N.+ b           ∎))
    where open ≡-Reasoning

<⇒∃ : ∀ {x y} → x < y → ∃[ k ] (y ≈ x + ⁺ suc k)
<⇒∃ {x} {y} x<y with ≤⇒∃ (unwrap< x<y)
... | k , e = k , ≈-trans e (≈-trans (+-assoc x 1ℤ (⁺ k)) (+-cong (≈-refl {x}) (⁺-suc k)))

∃⇒< : ∀ {x y} k → y ≈ x + ⁺ suc k → x < y
∃⇒< {x} {y} k e = <ᶻ (∃⇒≤ k (≈-trans e (≈-trans (+-cong (≈-refl {x}) (≈-sym (⁺-suc k))) (≈-sym (+-assoc x 1ℤ (⁺ k))))))

-- The order is well defined on classes.
≤-resp-≈ : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ≤ y → x′ ≤ y′
≤-resp-≈ {x} {x′} {y} {y′} p q x≤y with ≤⇒∃ x≤y
... | k , e = ∃⇒≤ k (begin
  y′          ≈⟨ ≈-sym q ⟩
  y           ≈⟨ e ⟩
  x + ⁺ k     ≈⟨ +-cong p ≈-refl ⟩
  x′ + ⁺ k    ∎)
  where open ≈-Reasoning

<-resp-≈ : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
<-resp-≈ p q (<ᶻ h) = <ᶻ (≤-resp-≈ (+-cong p ≈-refl) q h)

-- ≤ is a total order.
≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y
≤-reflexive {x} {y} x≈y = ∃⇒≤ 0 (≈-trans (≈-sym x≈y) (≈-sym (+-identityʳ x)))

≤-refl : ∀ {x} → x ≤ x
≤-refl = ≤-reflexive ≈-refl

≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
≤-trans {x} {y} {z} x≤y y≤z with ≤⇒∃ x≤y | ≤⇒∃ y≤z
... | k , e | l , f = ∃⇒≤ (k N.+ l) (begin
  z                   ≈⟨ f ⟩
  y + ⁺ l             ≈⟨ +-cong e ≈-refl ⟩
  (x + ⁺ k) + ⁺ l     ≈⟨ +-assoc x (⁺ k) (⁺ l) ⟩
  x + (⁺ k + ⁺ l)     ≈⟨ +-cong (≈-refl {x}) (≈-sym (⁺-+ k l)) ⟩
  x + ⁺ (k N.+ l)     ∎)
  where open ≈-Reasoning

≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y
≤-antisym {a ⊖ b} {c ⊖ d} (≤ᶻ p) (≤ᶻ q) =
  ≈ᶻ (N.≤-antisym p q)

≤-total : ∀ x y → x ≤ y ⊎ y ≤ x
≤-total (a ⊖ b) (c ⊖ d) with N.≤-total (a N.+ d) (c N.+ b)
... | inj₁ p = inj₁ (≤ᶻ p)
... | inj₂ q = inj₂ (≤ᶻ q)

_≤?_ : (x y : ℤ) → Dec (x ≤ y)
(a ⊖ b) ≤? (c ⊖ d) with (a N.+ d) N.≤? (c N.+ b)
... | yes p = yes (≤ᶻ p)
... | no ¬p = no λ { (≤ᶻ p) → ¬p p }

<⇒≤ : ∀ {x y} → x < y → x ≤ y
<⇒≤ {x} {y} x<y with <⇒∃ x<y
... | k , e = ∃⇒≤ (suc k) e

<-irrefl : ∀ {x} → ¬ (x < x)
<-irrefl {x} x<x with <⇒∃ x<x
... | k , e = N.zero≢suc (⁺-injective (begin
  ⁺ 0                  ≈⟨ ≈-sym (+-inverseʳ x) ⟩
  x + - x              ≈⟨ +-cong e ≈-refl ⟩
  (x + ⁺ suc k) + - x  ≈⟨ solveℤ #2 (λ x y → (x ⊕ y) ⊕ (⊝ x) ≐ y) ≈-refl x (⁺ suc k) ⟩
  ⁺ suc k              ∎))
  where open ≈-Reasoning

<-trans : ∀ {x y z} → x < y → y < z → x < z
<-trans x<y y<z = <ᶻ (≤-trans (unwrap< x<y) (<⇒≤ y<z))

≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
≤-<-trans {x} {y} x≤y y<z = <ᶻ (≤-trans (+-mono x≤y) (unwrap< y<z))
  where
    +-mono : x ≤ y → x + 1ℤ ≤ y + 1ℤ
    +-mono x≤y with ≤⇒∃ x≤y
    ... | k , e = ∃⇒≤ k (begin
      y + 1ℤ            ≈⟨ +-cong e ≈-refl ⟩
      (x + ⁺ k) + 1ℤ    ≈⟨ solveℤ #3 (λ x k o → (x ⊕ k) ⊕ o ≐ (x ⊕ o) ⊕ k) ≈-refl x (⁺ k) 1ℤ ⟩
      (x + 1ℤ) + ⁺ k    ∎)
      where open ≈-Reasoning

<-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
<-≤-trans x<y y≤z = <ᶻ (≤-trans (unwrap< x<y) y≤z)

≤⇒≯ : ∀ {x y} → x ≤ y → ¬ (y < x)
≤⇒≯ x≤y y<x = <-irrefl (≤-<-trans x≤y y<x)

-- Trichotomy.
data Tri (x y : ℤ) : Set where
  tri< : x < y → Tri x y
  tri≈ : x ≈ y → Tri x y
  tri> : y < x → Tri x y

-- `compare` is opaque: it is used by case analysis on its result, and
-- keeping it from unfolding avoids costly symbolic evaluation of
-- comparisons between variables during type checking (Chapter 4).
opaque
  compare : ∀ x y → Tri x y
  compare x y with ≤-total x y
  ... | inj₂ y≤x with x ≟ y
  ...   | yes x≈y = tri≈ x≈y
  ...   | no x≉y with ≤⇒∃ y≤x
  ...     | zero  , e = ⊥-elim (x≉y (≈-trans e (+-identityʳ y)))
  ...     | suc k , e = tri> (∃⇒< k e)
  compare x y | inj₁ x≤y with x ≟ y
  ...   | yes x≈y = tri≈ x≈y
  ...   | no x≉y with ≤⇒∃ x≤y
  ...     | zero  , e = ⊥-elim (x≉y (≈-sym (≈-trans e (+-identityʳ x))))
  ...     | suc k , e = tri< (∃⇒< k e)

≮⇒≥ : ∀ {x y} → ¬ (x < y) → y ≤ x
≮⇒≥ {x} {y} ¬x<y with compare x y
... | tri< x<y = ⊥-elim (¬x<y x<y)
... | tri≈ x≈y = ≤-reflexive (≈-sym x≈y)
... | tri> y<x = <⇒≤ y<x

_<?_ : (x y : ℤ) → Dec (x < y)
x <? y with (x + 1ℤ) ≤? y
... | yes p = yes (<ᶻ p)
... | no ¬p = no λ { (<ᶻ p) → ¬p p }

-- Discreteness: there is no integer strictly between x and x + 1.
discrete : ∀ {x y} → x < y → y < x + 1ℤ → ⊥
discrete x<y y<x+1 = <-irrefl (<-≤-trans y<x+1 (unwrap< x<y))

-- Compatibility of the order with addition.
+-monoˡ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
+-monoˡ-≤ z {x} {y} x≤y with ≤⇒∃ x≤y
... | k , e = ∃⇒≤ k (begin
  y + z            ≈⟨ +-cong e ≈-refl ⟩
  (x + ⁺ k) + z    ≈⟨ solveℤ #3 (λ x k z → (x ⊕ k) ⊕ z ≐ (x ⊕ z) ⊕ k) ≈-refl x (⁺ k) z ⟩
  (x + z) + ⁺ k    ∎)
  where open ≈-Reasoning

+-monoʳ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
+-monoʳ-≤ z {x} {y} x≤y = ≤-resp-≈ (+-comm x z) (+-comm y z) (+-monoˡ-≤ z x≤y)

+-mono-≤ : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → x + y ≤ x′ + y′
+-mono-≤ {x} {x′} {y} {y′} p q = ≤-trans (+-monoˡ-≤ y p) (+-monoʳ-≤ x′ q)

+-monoˡ-< : ∀ z {x y} → x < y → x + z < y + z
+-monoˡ-< z {x} {y} x<y = <ᶻ (≤-resp-≈ (solveℤ #3 (λ x o z → (x ⊕ o) ⊕ z ≐ (x ⊕ z) ⊕ o) ≈-refl x 1ℤ z) ≈-refl
                                    (+-monoˡ-≤ z (unwrap< x<y)))

+-cancelˡ-≤ : ∀ z {x y} → x + z ≤ y + z → x ≤ y
+-cancelˡ-≤ z {x} {y} le = ≤-resp-≈ (lemma x) (lemma y) (+-monoˡ-≤ (- z) le)
  where
    lemma : ∀ w → (w + z) + - z ≈ w
    lemma w = solveℤ #2 (λ w z → (w ⊕ z) ⊕ (⊝ z) ≐ w) ≈-refl w z

+-cancelˡ-< : ∀ z {x y} → x + z < y + z → x < y
+-cancelˡ-< z {x} {y} lt = ≮⇒≥-flip λ y≤x → ≤⇒≯ (+-monoˡ-≤ z y≤x) lt
  where
    ≮⇒≥-flip : ¬ (y ≤ x) → x < y
    ≮⇒≥-flip ¬y≤x with compare x y
    ... | tri< x<y = x<y
    ... | tri≈ x≈y = ⊥-elim (¬y≤x (≤-reflexive (≈-sym x≈y)))
    ... | tri> y<x = ⊥-elim (¬y≤x (<⇒≤ y<x))

-- Positive and non-negative integers.
NonNeg Pos : ℤ → Set
NonNeg x = 0ℤ ≤ x
Pos x = 0ℤ < x

nonneg⇒∃ : ∀ {x} → NonNeg x → ∃[ n ] (x ≈ ⁺ n)
nonneg⇒∃ {x} 0≤x with ≤⇒∃ 0≤x
... | n , e = n , ≈-trans e (+-identityˡ (⁺ n))

pos⇒∃ : ∀ {x} → Pos x → ∃[ n ] (x ≈ ⁺ suc n)
pos⇒∃ {x} 0<x with <⇒∃ 0<x
... | n , e = n , ≈-trans e (+-identityˡ (⁺ suc n))

⁺-nonneg : ∀ n → NonNeg (⁺ n)
⁺-nonneg n = ∃⇒≤ n (≈-sym (+-identityˡ (⁺ n)))

⁺suc-pos : ∀ n → Pos (⁺ suc n)
⁺suc-pos n = ∃⇒< n (≈-sym (+-identityˡ (⁺ suc n)))

0<1 : 0ℤ < 1ℤ
0<1 = ⁺suc-pos 0

-- Compatibility of the order with multiplication by non-negative and by
-- positive integers.
*-monoʳ-≤-nonneg : ∀ {z} → NonNeg z → ∀ {x y} → x ≤ y → x * z ≤ y * z
*-monoʳ-≤-nonneg {z} 0≤z {x} {y} x≤y with nonneg⇒∃ 0≤z | ≤⇒∃ x≤y
... | m , z≈m | k , e = ∃⇒≤ (k N.* m) (begin
  y * z                    ≈⟨ *-cong e z≈m ⟩
  (x + ⁺ k) * ⁺ m          ≈⟨ *-distribʳ-+ (⁺ m) x (⁺ k) ⟩
  x * ⁺ m + ⁺ k * ⁺ m      ≈⟨ +-cong (*-cong (≈-refl {x}) (≈-sym z≈m)) (≈-sym (⁺-* k m)) ⟩
  x * z + ⁺ (k N.* m)      ∎)
  where open ≈-Reasoning

*-monoʳ-<-pos : ∀ {z} → Pos z → ∀ {x y} → x < y → x * z < y * z
*-monoʳ-<-pos {z} 0<z {x} {y} x<y with pos⇒∃ 0<z | <⇒∃ x<y
... | m , z≈m | k , e = ∃⇒< (m N.+ k N.* suc m) (begin
  y * z                              ≈⟨ *-cong e z≈m ⟩
  (x + ⁺ suc k) * ⁺ suc m            ≈⟨ *-distribʳ-+ (⁺ suc m) x (⁺ suc k) ⟩
  x * ⁺ suc m + ⁺ suc k * ⁺ suc m    ≈⟨ +-cong (*-cong (≈-refl {x}) (≈-sym z≈m)) (≈-sym (⁺-* (suc k) (suc m))) ⟩
  x * z + ⁺ suc (m N.+ k N.* suc m)  ∎)
  where open ≈-Reasoning

-- Cancellation of a positive factor.
*-cancelʳ-≤-pos : ∀ {z} → Pos z → ∀ {x y} → x * z ≤ y * z → x ≤ y
*-cancelʳ-≤-pos 0<z {x} {y} le = ≮⇒≥ λ y<x → ≤⇒≯ le (*-monoʳ-<-pos 0<z y<x)

*-cancelʳ-<-pos : ∀ {z} → Pos z → ∀ {x y} → x * z < y * z → x < y
*-cancelʳ-<-pos {z} 0<z {x} {y} lt with compare x y
... | tri< x<y = x<y
... | tri≈ x≈y = ⊥-elim (<-irrefl (<-resp-≈ (*-cong x≈y (≈-refl {z})) ≈-refl lt))
... | tri> y<x = ⊥-elim (<-irrefl (<-trans lt (*-monoʳ-<-pos 0<z y<x)))

*-cancelʳ-≈-pos : ∀ {z} → Pos z → ∀ {x y} → x * z ≈ y * z → x ≈ y
*-cancelʳ-≈-pos 0<z e =
  ≤-antisym (*-cancelʳ-≤-pos 0<z (≤-reflexive e)) (*-cancelʳ-≤-pos 0<z (≤-reflexive (≈-sym e)))

-- Products of positive and non-negative integers.
pos*pos : ∀ {x y} → Pos x → Pos y → Pos (x * y)
pos*pos {x} {y} 0<x 0<y = <-resp-≈ (*-zeroˡ y) ≈-refl (*-monoʳ-<-pos 0<y 0<x)

nonneg*nonneg : ∀ {x y} → NonNeg x → NonNeg y → NonNeg (x * y)
nonneg*nonneg {x} {y} 0≤x 0≤y = ≤-resp-≈ (*-zeroˡ y) ≈-refl (*-monoʳ-≤-nonneg 0≤y 0≤x)

pos+nonneg : ∀ {x y} → Pos x → NonNeg y → Pos (x + y)
pos+nonneg {x} {y} 0<x 0≤y = <-≤-trans 0<x (≤-resp-≈ (+-identityʳ x) ≈-refl (+-monoʳ-≤ x 0≤y))

-- Negation reverses the order.
neg-anti-≤ : ∀ {x y} → x ≤ y → - y ≤ - x
neg-anti-≤ {x} {y} x≤y with ≤⇒∃ x≤y
... | k , e = ∃⇒≤ k (begin
  - x                  ≈⟨ solveℤ #2 (λ x k → ⊝ x ≐ ⊝ (x ⊕ k) ⊕ k) ≈-refl x (⁺ k) ⟩
  - (x + ⁺ k) + ⁺ k    ≈⟨ +-cong (-‿cong (≈-sym e)) ≈-refl ⟩
  - y + ⁺ k            ∎)
  where open ≈-Reasoning

neg-anti-< : ∀ {x y} → x < y → - y < - x
neg-anti-< {x} {y} x<y with <⇒∃ x<y
... | k , e = ∃⇒< k (begin
  - x                     ≈⟨ solveℤ #2 (λ x k → ⊝ x ≐ ⊝ (x ⊕ k) ⊕ k) ≈-refl x (⁺ suc k) ⟩
  - (x + ⁺ suc k) + ⁺ suc k  ≈⟨ +-cong (-‿cong (≈-sym e)) ≈-refl ⟩
  - y + ⁺ suc k           ∎)
  where open ≈-Reasoning

-- The embedding of ℕ preserves and reflects the order.
⁺-mono-≤ : ∀ {m n} → m N.≤ n → ⁺ m ≤ ⁺ n
⁺-mono-≤ {m} (k , refl) = ∃⇒≤ k (⁺-+ m k)

⁺-cancel-≤ : ∀ {m n} → ⁺ m ≤ ⁺ n → m N.≤ n
⁺-cancel-≤ {m} {n} (≤ᶻ le) = subst₂ N._≤_ (N.+-identityʳ m) (N.+-identityʳ n) le

-- Absolute value, as a natural number (opaque; characterised below).
opaque
  ∣_∣ : ℤ → ℕ
  ∣ x ∣ with sign x
  ... | nonneg n _ = n
  ... | negsuc n _ = suc n

opaque
  unfolding ∣_∣

  -- Every integer is at most its absolute value.
  x≤⁺∣x∣ : ∀ x → x ≤ ⁺ ∣ x ∣
  x≤⁺∣x∣ x with sign x
  ... | nonneg n x≈n = ≤-reflexive x≈n
  ... | negsuc n x≈- =
    ≤-trans (≤-reflexive (≈-trans x≈- (≈-sym (-⁺≈-[] (suc n)))))
      (≤-trans (≤-resp-≈ ≈-refl -0≈0 (neg-anti-≤ (⁺-nonneg (suc n)))) (⁺-nonneg (suc n)))

------------------------------------------------------------------------
-- 3.4 Countable sets and the Continuum Hypothesis
--
-- For a quotient set (a setoid), functions must respect the equivalence.
-- A set is *countable* when it can be listed by ℕ (a surjection from ℕ),
-- and *enumerable* when it is in bijection with ℕ.

module _ {a ℓ} (S : Setoid a ℓ) where
  open Setoid S renaming (Carrier to A; _≈_ to _∼_)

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

  enumerable⇒countable : Enumerable → Countable
  enumerable⇒countable e = record
    { list = Enumerable.to e ; complete = λ x → Enumerable.from e x , Enumerable.to∘from e x }

-- Plain sets, with ≡ as their equality.
≡-setoid : Set → Setoid 0ℓ 0ℓ
≡-setoid A = record { Carrier = A ; _≈_ = _≡_
                    ; isEquivalence = record { refl~ = refl ; sym~ = sym ; trans~ = trans } }

private
  -- Parity of a natural number: n = k + k or n = (k + k) + 1.
  data Parity : ℕ → Set where
    even : ∀ k → Parity (k N.+ k)
    odd  : ∀ k → Parity (suc (k N.+ k))

  parity : ∀ n → Parity n
  parity zero = even 0
  parity (suc n) with parity n
  ... | even k = odd k
  ... | odd k  = subst Parity (cong suc (N.+-suc k k)) (even (suc k))

  double-injective : ∀ {m n} → m N.+ m ≡ n N.+ n → m ≡ n
  double-injective {zero}  {zero}  _ = refl
  double-injective {zero}  {suc n} ()
  double-injective {suc m} {zero}  ()
  double-injective {suc m} {suc n} e =
    cong suc (double-injective (N.suc-injective (trans (sym (N.+-suc m m)) (trans (N.suc-injective e) (N.+-suc n n)))))

  even≢odd : ∀ m n → m N.+ m ≢ suc (n N.+ n)
  even≢odd zero    n ()
  even≢odd (suc m) zero e with trans (sym (N.+-suc m m)) (N.suc-injective e)
  ... | ()
  even≢odd (suc m) (suc n) e =
    even≢odd m n (N.suc-injective (trans (sym (N.+-suc m m)) (trans (N.suc-injective e) (cong suc (N.+-suc n n)))))

  -- The position of an integer in the list 0, −1, 1, −2, 2, …
  position : ∀ {x} → Sign x → ℕ
  position (nonneg n _) = n N.+ n
  position (negsuc n _) = suc (n N.+ n)

-- ℤ is enumerable.
ℤ-enumerable : Enumerable ℤ-setoid
ℤ-enumerable = record
  { to = to ; from = from ; from-cong = from-cong ; from∘to = from∘to ; to∘from = to∘from }
  where
    toP : ∀ {n} → Parity n → ℤ
    toP (even k) = ⁺ k
    toP (odd k)  = -[ suc k ]

    to : ℕ → ℤ
    to n = toP (parity n)

    from : ℤ → ℕ
    from x = position (sign x)

    -- Two normal forms of the same class coincide.
    sign-unique : ∀ {x y} (s : Sign x) (t : Sign y) → x ≈ y → position s ≡ position t
    sign-unique (nonneg m p) (nonneg n q) e = cong (λ k → k N.+ k) (⁺-injective (≈-trans (≈-sym p) (≈-trans e q)))
    sign-unique (nonneg m p) (negsuc n q) e = ⊥-elim (⁺≉-[suc] (≈-trans (≈-sym p) (≈-trans e q)))
    sign-unique (negsuc m p) (nonneg n q) e = ⊥-elim (⁺≉-[suc] (≈-trans (≈-sym q) (≈-trans (≈-sym e) p)))
    sign-unique (negsuc m p) (negsuc n q) e =
      cong (λ k → suc (k N.+ k)) (N.suc-injective (lemma (≈-trans (≈-sym p) (≈-trans e q))))
      where
        lemma : ∀ {a b} → -[ a ] ≈ -[ b ] → a ≡ b
        lemma {a} {b} (≈ᶻ e) = sym e

    from-cong : ∀ {x y} → x ≈ y → from x ≡ from y
    from-cong {x} {y} e = sign-unique (sign x) (sign y) e

    from∘toP : ∀ {n} (p : Parity n) → from (toP p) ≡ n
    from∘toP (even k) = sign-unique (sign (⁺ k)) (nonneg k ≈-refl) ≈-refl
    from∘toP (odd k)  = sign-unique (sign -[ suc k ]) (negsuc k ≈-refl) ≈-refl

    from∘to : ∀ n → from (to n) ≡ n
    from∘to n = from∘toP (parity n)

    -- to (k + k) ≈ ⁺ k  and  to (k + k + 1) ≈ -[ k + 1 ]
    to-even : ∀ k → to (k N.+ k) ≈ ⁺ k
    to-even k = lemma (parity (k N.+ k)) refl
      where
        lemma : ∀ {n} (p : Parity n) → n ≡ k N.+ k → toP p ≈ ⁺ k
        lemma (even j) e = ≈-reflexive (cong ⁺_ (double-injective e))
        lemma (odd j)  e = ⊥-elim (even≢odd k j (sym e))

    to-odd : ∀ k → to (suc (k N.+ k)) ≈ -[ suc k ]
    to-odd k = lemma (parity (suc (k N.+ k))) refl
      where
        lemma : ∀ {n} (p : Parity n) → n ≡ suc (k N.+ k) → toP p ≈ -[ suc k ]
        lemma (even j) e = ⊥-elim (even≢odd j k e)
        lemma (odd j)  e = ≈-reflexive (cong (λ i → -[ suc i ]) (double-injective (N.suc-injective e)))

    to∘from : ∀ x → to (from x) ≈ x
    to∘from x with sign x
    ... | nonneg n p = ≈-trans (to-even n) (≈-sym p)
    ... | negsuc n p = ≈-trans (to-odd n) (≈-sym p)

-- ℕ × ℕ is countable: list the pairs along the diagonals
--   (0,0), (1,0), (0,1), (2,0), (1,1), (0,2), …
next : ℕ × ℕ → ℕ × ℕ
next (zero  , b) = suc b , 0
next (suc a , b) = a , suc b

unpair : ℕ → ℕ × ℕ
unpair zero    = 0 , 0
unpair (suc n) = next (unpair n)

private
  -- Walking k steps along a diagonal.
  walk : ∀ k a b n → unpair n ≡ (k N.+ a , b) → unpair (n N.+ k) ≡ (a , k N.+ b)
  walk zero    a b n e = subst (λ m → unpair m ≡ (a , b)) (sym (N.+-identityʳ n)) e
  walk (suc k) a b n e =
    subst₂ (λ m c → unpair m ≡ (a , c)) (sym (N.+-suc n k)) (N.+-suc k b)
      (walk k a (suc b) (suc n) (cong next e))

  -- The first pair of each diagonal is reached.
  diagonal : ∀ d → ∃[ n ] (unpair n ≡ (d , 0))
  diagonal zero    = 0 , refl
  diagonal (suc d) with diagonal d
  ... | n , e = suc (n N.+ d) , cong next
        (subst (λ c → unpair (n N.+ d) ≡ (0 , c)) (N.+-identityʳ d)
               (walk d 0 0 n (subst (λ c → unpair n ≡ (c , 0)) (sym (N.+-identityʳ d)) e)))

ℕ×ℕ-countable : Countable (≡-setoid (ℕ × ℕ))
ℕ×ℕ-countable = record { list = unpair ; complete = complete }
  where
    complete : ∀ p → ∃[ n ] (unpair n ≡ p)
    complete (a , b) with diagonal (b N.+ a)
    ... | n , e = n N.+ b , subst (λ c → unpair (n N.+ b) ≡ (a , c)) (N.+-identityʳ b) (walk b a 0 n e)

-- Cantor's theorem: the set of infinite binary sequences (equivalently,
-- of subsets of ℕ) is not countable.  This is the starting point of the
-- discussion of the Continuum Hypothesis in Section 3.4; its formal
-- statement, about subsets of ℝ, is given in Chapter 5.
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
