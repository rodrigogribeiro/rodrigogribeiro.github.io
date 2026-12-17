------------------------------------------------------------------------
-- Chapter 6 — Complex numbers
--
--   6.1 Construction of ℂ and its arithmetic
--   6.2 ℂ is not orderable
--   6.3 Algebraic and transcendental numbers
--   6.4 Beyond the complex numbers
--
-- The book builds ℂ as the set ℝ × ℝ of pairs of real numbers.  Nothing
-- in that construction depends on ℝ being *the* real numbers: only its
-- field axioms and its order are used.  So this chapter is written for an
-- arbitrary ordered field A (Section 4.4's `IsOrderedField`), and ℂ is
-- recovered by instantiating A with ℝ (or, already now, with ℚ, which
-- gives the "Gaussian rationals" ℚ(i)).
--
-- Likewise, Section 6.3 is proved for any field K of characteristic
-- zero: the algebraic elements of K (the roots of non-zero polynomials
-- with integer coefficients) form a countable set, so if K itself is not
-- countable — as ℝ and ℂ are not — then K has transcendental elements.
--
-- The last part of the file instantiates the generic constructions with
-- the ordered field ℝ of Chapter 5: ℂ = ℝ × ℝ is a field that admits no
-- order, the algebraic reals are countable, transcendental reals exist,
-- and the real quaternions are not commutative.
--
-- Section 6.3 uses the classical principles of `Classical`, so this
-- module is not --safe.
------------------------------------------------------------------------

module Ch6Complex where

open import Level using (Level; 0ℓ)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Algebra.Bundles using (CommutativeRing)

open import Ch1Preliminaries using (IsEquivalence; Setoid)
import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
import Ch3Integers as Z
open Z using (ℤ; _⊖_; 0ℤ; 1ℤ; ≈ᶻ; Countable)
open import Ch4Rationals using (IsOrderedField; module OrderedFieldProperties)
open import Classical using (excluded-middle; decide; ¬∀⇒∃¬)

------------------------------------------------------------------------
-- Fields
--
-- A field is an ordered field without the order: the axioms of a
-- commutative ring with 0 ≠ 1, in which every non-zero element has a
-- multiplicative inverse.  The field names mirror those of
-- `IsOrderedField` (suffix ᶠ).

record IsField {a : Level} {A : Set a} (_≈_ : A → A → Set)
               (_+_ _*_ : A → A → A) (-_ : A → A) (0# 1# : A) : Set a where
  field
    isEquivalence : IsEquivalence _≈_
    +-congᶠ      : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x + y) ≈ (x′ + y′)
    *-congᶠ      : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (x * y) ≈ (x′ * y′)
    -‿congᶠ      : ∀ {x y} → x ≈ y → (- x) ≈ (- y)
    +-assocᶠ     : ∀ x y z → ((x + y) + z) ≈ (x + (y + z))
    +-commᶠ      : ∀ x y → (x + y) ≈ (y + x)
    +-identityˡᶠ : ∀ x → (0# + x) ≈ x
    +-inverseˡᶠ  : ∀ x → ((- x) + x) ≈ 0#
    *-assocᶠ     : ∀ x y z → ((x * y) * z) ≈ (x * (y * z))
    *-commᶠ      : ∀ x y → (x * y) ≈ (y * x)
    *-identityˡᶠ : ∀ x → (1# * x) ≈ x
    distribˡᶠ    : ∀ x y z → (x * (y + z)) ≈ ((x * y) + (x * z))
    0≉1ᶠ         : ¬ (0# ≈ 1#)
    *-inverseᶠ   : ∀ x → ¬ (x ≈ 0#) → ∃[ y ] ((x * y) ≈ 1#)

-- Every ordered field is a field.
orderedField⇒field : ∀ {a} {A : Set a} {_≈_ _≤_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A} →
                     IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1# → IsField _≈_ _+_ _*_ -_ 0# 1#
orderedField⇒field O = record
  { isEquivalence = isEquivalence
  ; +-congᶠ = +-congᶠ ; *-congᶠ = *-congᶠ ; -‿congᶠ = -‿congᶠ
  ; +-assocᶠ = +-assocᶠ ; +-commᶠ = +-commᶠ ; +-identityˡᶠ = +-identityˡᶠ ; +-inverseˡᶠ = +-inverseˡᶠ
  ; *-assocᶠ = *-assocᶠ ; *-commᶠ = *-commᶠ ; *-identityˡᶠ = *-identityˡᶠ ; distribˡᶠ = distribˡᶠ
  ; 0≉1ᶠ = 0≉1ᶠ ; *-inverseᶠ = *-inverseᶠ }
  where open IsOrderedField O

-- The field axioms make A a commutative ring of the standard library, so
-- that its library of algebraic lemmas (and its ring solver) can be used.
module FieldProperties {a : Level} {A : Set a} {_≈_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A}
                       (F : IsField _≈_ _+_ _*_ -_ 0# 1#) where
  open IsField F
  open IsEquivalence isEquivalence using (refl~; sym~; trans~)

  commutativeRing : CommutativeRing a 0ℓ
  commutativeRing = record
    { Carrier = A ; _≈_ = _≈_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0# ; 1# = 1#
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record
                  { isEquivalence = record { refl = refl~ ; sym = sym~ ; trans = trans~ }
                  ; ∙-cong = +-congᶠ }
                ; assoc = +-assocᶠ }
              ; identity = +-identityˡᶠ , λ x → trans~ (+-commᶠ x 0#) (+-identityˡᶠ x) }
            ; inverse = +-inverseˡᶠ , λ x → trans~ (+-commᶠ x (- x)) (+-inverseˡᶠ x)
            ; ⁻¹-cong = -‿congᶠ }
          ; comm = +-commᶠ }
        ; *-cong = *-congᶠ
        ; *-assoc = *-assocᶠ
        ; *-identity = *-identityˡᶠ , λ x → trans~ (*-commᶠ x 1#) (*-identityˡᶠ x)
        ; distrib = distribˡᶠ , λ x y z → trans~ (*-commᶠ (y + z) x)
                                          (trans~ (distribˡᶠ x y z) (+-congᶠ (*-commᶠ x y) (*-commᶠ x z))) }
      ; *-comm = *-commᶠ } }

  -- A as a quotient set, in the sense of Chapter 1.
  setoid : Setoid a 0ℓ
  setoid = record { Carrier = A ; _≈_ = _≈_ ; isEquivalence = isEquivalence }

  open CommutativeRing commutativeRing using (zeroˡ; zeroʳ; *-identityʳ)
  open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid commutativeRing)

  -- If x·w = 1 then x·y = 0 forces y = 0.
  cancel : ∀ x y w → (x * w) ≈ 1# → (x * y) ≈ 0# → y ≈ 0#
  cancel x y w xw≈1 xy≈0 = begin
    y              ≈⟨ sym~ (*-identityˡᶠ y) ⟩
    1# * y         ≈⟨ *-congᶠ (sym~ xw≈1) refl~ ⟩
    (x * w) * y    ≈⟨ *-congᶠ (*-commᶠ x w) refl~ ⟩
    (w * x) * y    ≈⟨ *-assocᶠ w x y ⟩
    w * (x * y)    ≈⟨ *-congᶠ refl~ xy≈0 ⟩
    w * 0#         ≈⟨ zeroʳ w ⟩
    0#             ∎

  -- A field has no zero divisors.  Constructively we only get that if
  -- x·y = 0 then x and y cannot both be non-zero; with excluded middle
  -- this gives the usual "x = 0 or y = 0" (used in Section 6.3).
  no-zero-divisors : ∀ x y → (x * y) ≈ 0# → ¬ (x ≈ 0#) → y ≈ 0#
  no-zero-divisors x y xy≈0 x≉0 = cancel x y (proj₁ (*-inverseᶠ x x≉0)) (proj₂ (*-inverseᶠ x x≉0)) xy≈0

  integral : ∀ x y → (x * y) ≈ 0# → (x ≈ 0#) ⊎ (y ≈ 0#)
  integral x y xy≈0 = by-cases (excluded-middle (x ≈ 0#))
    where
      by-cases : (x ≈ 0#) ⊎ ¬ (x ≈ 0#) → (x ≈ 0#) ⊎ (y ≈ 0#)
      by-cases (inj₁ x≈0) = inj₁ x≈0
      by-cases (inj₂ x≉0) = inj₂ (no-zero-divisors x y xy≈0 x≉0)

  -- A square is zero only if its root is: x·x = 0 ⇒ ¬¬ (x = 0).
  square≈0 : ∀ x → (x * x) ≈ 0# → ¬ ¬ (x ≈ 0#)
  square≈0 x xx≈0 x≉0 = x≉0 (no-zero-divisors x x xx≈0 x≉0)

------------------------------------------------------------------------
-- Integers in an arbitrary commutative ring, and a ring solver
--
-- Every commutative ring R receives the integers: n ∈ ℕ is sent to
-- 1 + 1 + ⋯ + 1 (n times) and the integer a − b (Chapter 3's class of
-- the pair (a , b)) to n(a) − n(b).  This map is a ring homomorphism.
-- It is used twice: to evaluate polynomials with integer coefficients
-- in Section 6.3, and as the coefficient map of the standard library's
-- ring solver, which then proves polynomial identities in R
-- automatically (normalising both sides with integer coefficients).
--
-- The definitions are arranged so that 0 and 1 are sent to exactly the
-- ring's 0 and 1: then the solver's constants `con 0ℤ` and `con 1ℤ` are
-- literally 0 and 1 of R.

module RingTools {c : Level} (R : CommutativeRing c 0ℓ) where
  open CommutativeRing R
  open import Algebra.Properties.Ring ring
    using (-0#≈0#; -‿+-comm; ⁻¹-anti-homo‿-; [y-z]x≈yx-zx; x[y-z]≈xy-xz; -‿involutive)
  open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup using (interchange)
  open import Relation.Binary.Reasoning.Setoid setoid

  nat : ℕ → Carrier
  nat zero          = 0#
  nat (suc zero)    = 1#
  nat (suc (suc n)) = 1# + nat (suc n)

  nat-suc : ∀ n → nat (suc n) ≈ 1# + nat n
  nat-suc zero    = sym (+-identityʳ 1#)
  nat-suc (suc n) = refl

  nat-+ : ∀ m n → nat (m N.+ n) ≈ nat m + nat n
  nat-+ zero    n = sym (+-identityˡ (nat n))
  nat-+ (suc m) n = begin
    nat (suc (m N.+ n))      ≈⟨ nat-suc (m N.+ n) ⟩
    1# + nat (m N.+ n)       ≈⟨ +-congˡ (nat-+ m n) ⟩
    1# + (nat m + nat n)     ≈⟨ sym (+-assoc 1# (nat m) (nat n)) ⟩
    (1# + nat m) + nat n     ≈⟨ +-congʳ (sym (nat-suc m)) ⟩
    nat (suc m) + nat n      ∎

  nat-* : ∀ m n → nat (m N.* n) ≈ nat m * nat n
  nat-* zero    n = sym (zeroˡ (nat n))
  nat-* (suc m) n = begin
    nat (n N.+ m N.* n)            ≈⟨ nat-+ n (m N.* n) ⟩
    nat n + nat (m N.* n)          ≈⟨ +-cong (sym (*-identityˡ (nat n))) (nat-* m n) ⟩
    1# * nat n + nat m * nat n     ≈⟨ sym (distribʳ (nat n) 1# (nat m)) ⟩
    (1# + nat m) * nat n           ≈⟨ *-congʳ (sym (nat-suc m)) ⟩
    nat (suc m) * nat n            ∎

  -- The image of an integer.
  fromℤ : ℤ → Carrier
  fromℤ (a ⊖ zero)  = nat a
  fromℤ (a ⊖ suc b) = nat a - nat (suc b)

  fromℤ-def : ∀ a b → fromℤ (a ⊖ b) ≈ nat a - nat b
  fromℤ-def a zero    = sym (trans (+-congˡ -0#≈0#) (+-identityʳ (nat a)))
  fromℤ-def a (suc b) = refl

  -- (p + q) − (r + s) = (p − r) + (q − s)
  sub-interchange : ∀ p q r s → (p + q) - (r + s) ≈ (p - r) + (q - s)
  sub-interchange p q r s = trans (+-congˡ (sym (-‿+-comm r s))) (interchange p q (- r) (- s))

  -- (x + w) − (y + w) = x − y
  sub-cancel : ∀ x y w → (x + w) - (y + w) ≈ x - y
  sub-cancel x y w = trans (sub-interchange x w y w) (trans (+-congˡ (-‿inverseʳ w)) (+-identityʳ (x - y)))

  sub-cong : ∀ {x y z w} → x + w ≈ z + y → x - y ≈ z - w
  sub-cong {x} {y} {z} {w} e = begin
    x - y                ≈⟨ sym (sub-cancel x y w) ⟩
    (x + w) - (y + w)    ≈⟨ +-cong e (-‿cong (+-comm y w)) ⟩
    (z + y) - (w + y)    ≈⟨ sub-cancel z w y ⟩
    z - w                ∎

  -- The map respects the equality of integers ...
  fromℤ-cong : ∀ {x y} → x Z.≈ y → fromℤ x ≈ fromℤ y
  fromℤ-cong {a ⊖ b} {c ⊖ d} (≈ᶻ e) = begin
    fromℤ (a ⊖ b)   ≈⟨ fromℤ-def a b ⟩
    nat a - nat b   ≈⟨ sub-cong (trans (sym (nat-+ a d)) (trans (reflexive (≡.cong nat e)) (nat-+ c b))) ⟩
    nat c - nat d   ≈⟨ sym (fromℤ-def c d) ⟩
    fromℤ (c ⊖ d)   ∎

  -- ... and is a ring homomorphism (for the transparent operations of
  -- Chapter 3's `Coefficients`, which compute on closed integers).
  open Z.Coefficients using (_+ᶜ_; _*ᶜ_; -ᶜ_)

  fromℤ-+ : ∀ x y → fromℤ (x +ᶜ y) ≈ fromℤ x + fromℤ y
  fromℤ-+ (a ⊖ b) (c ⊖ d) = begin
    fromℤ ((a N.+ c) ⊖ (b N.+ d))        ≈⟨ fromℤ-def (a N.+ c) (b N.+ d) ⟩
    nat (a N.+ c) - nat (b N.+ d)        ≈⟨ +-cong (nat-+ a c) (-‿cong (nat-+ b d)) ⟩
    (nat a + nat c) - (nat b + nat d)    ≈⟨ sub-interchange (nat a) (nat c) (nat b) (nat d) ⟩
    (nat a - nat b) + (nat c - nat d)    ≈⟨ sym (+-cong (fromℤ-def a b) (fromℤ-def c d)) ⟩
    fromℤ (a ⊖ b) + fromℤ (c ⊖ d)        ∎

  fromℤ-neg : ∀ x → fromℤ (-ᶜ x) ≈ - fromℤ x
  fromℤ-neg (a ⊖ b) = begin
    fromℤ (b ⊖ a)       ≈⟨ fromℤ-def b a ⟩
    nat b - nat a       ≈⟨ sym (⁻¹-anti-homo‿- (nat a) (nat b)) ⟩
    - (nat a - nat b)   ≈⟨ -‿cong (sym (fromℤ-def a b)) ⟩
    - fromℤ (a ⊖ b)     ∎

  -- (p − q)(r − s) = (pr + qs) − (ps + qr)
  product-of-differences : ∀ p q r s → (p * r + q * s) - (p * s + q * r) ≈ (p - q) * (r - s)
  product-of-differences p q r s = sym (begin
    (p - q) * (r - s)                        ≈⟨ [y-z]x≈yx-zx (r - s) p q ⟩
    p * (r - s) - q * (r - s)                ≈⟨ +-cong (x[y-z]≈xy-xz p r s) (-‿cong (x[y-z]≈xy-xz q r s)) ⟩
    (p * r - p * s) - (q * r - q * s)        ≈⟨ +-congˡ (⁻¹-anti-homo‿- (q * r) (q * s)) ⟩
    (p * r - p * s) + (q * s - q * r)        ≈⟨ interchange (p * r) (- (p * s)) (q * s) (- (q * r)) ⟩
    (p * r + q * s) + (- (p * s) - q * r)    ≈⟨ +-congˡ (-‿+-comm (p * s) (q * r)) ⟩
    (p * r + q * s) - (p * s + q * r)        ∎)

  fromℤ-* : ∀ x y → fromℤ (x *ᶜ y) ≈ fromℤ x * fromℤ y
  fromℤ-* (a ⊖ b) (c ⊖ d) = begin
    fromℤ ((a N.* c N.+ b N.* d) ⊖ (a N.* d N.+ b N.* c))
      ≈⟨ fromℤ-def (a N.* c N.+ b N.* d) (a N.* d N.+ b N.* c) ⟩
    nat (a N.* c N.+ b N.* d) - nat (a N.* d N.+ b N.* c)
      ≈⟨ +-cong (trans (nat-+ (a N.* c) (b N.* d)) (+-cong (nat-* a c) (nat-* b d)))
                (-‿cong (trans (nat-+ (a N.* d) (b N.* c)) (+-cong (nat-* a d) (nat-* b c)))) ⟩
    (nat a * nat c + nat b * nat d) - (nat a * nat d + nat b * nat c)
      ≈⟨ product-of-differences (nat a) (nat b) (nat c) (nat d) ⟩
    (nat a - nat b) * (nat c - nat d)
      ≈⟨ sym (*-cong (fromℤ-def a b) (fromℤ-def c d)) ⟩
    fromℤ (a ⊖ b) * fromℤ (c ⊖ d)
      ∎

  -- The ring solver for R, with integer coefficients.
  open import Algebra.Solver.Ring.AlmostCommutativeRing
    using (AlmostCommutativeRing; fromCommutativeRing; _-Raw-AlmostCommutative⟶_)
  import Algebra.Solver.Ring as RingSolver

  integers⟶R : Z.Coefficients.rawRing -Raw-AlmostCommutative⟶ fromCommutativeRing R
  integers⟶R = record
    { ⟦_⟧ = fromℤ ; +-homo = fromℤ-+ ; *-homo = fromℤ-* ; -‿homo = fromℤ-neg
    ; 0-homo = refl ; 1-homo = refl }

  private
    coeff≟ : ∀ k l → Maybe (fromℤ k ≈ fromℤ l)
    coeff≟ k l with k Z.≟ l
    ... | yes e = just (fromℤ-cong e)
    ... | no _  = nothing

  module Solver = RingSolver Z.Coefficients.rawRing (fromCommutativeRing R) integers⟶R coeff≟

------------------------------------------------------------------------
-- 6.1 Construction of ℂ and its arithmetic
--
-- Let A be an ordered field.  A "complex number over A" is a pair
-- (a , b) of elements of A, written a + bi.  Two pairs are equal when
-- their components are, and
--
--     (a + bi) + (c + di) = (a + c) + (b + d)i
--     (a + bi) · (c + di) = (ac − bd) + (ad + bc)i.
--
-- These pairs form a field, and the number i = 0 + 1i satisfies
-- i² = −1.  The inverse of a non-zero a + bi is
--
--     (a + bi)⁻¹ = a/(a² + b²) − (b/(a² + b²)) i,
--
-- which needs a² + b² ≠ 0.  In an ordered field this holds because
-- squares are non-negative: a² + b² = 0 forces a² = b² = 0, hence
-- a = b = 0.  (For a field that is not ordered, what is needed is that
-- −1 is not a square; for instance over ℂ itself the construction
-- fails, since 1² + i² = 0.)

module Complex {a : Level} {A : Set a} {_≈′_ _≤′_ : A → A → Set} {_+′_ _*′_ : A → A → A} { -′_ : A → A } {0# 1# : A}
               (O : IsOrderedField _≈′_ _≤′_ _+′_ _*′_ -′_ 0# 1#) where

  -- Infix names (with precedences) for the operations of A.
  infix  4 _≈_ _≤_
  infixl 6 _+_ _-_
  infixl 7 _*_
  infix  8 -_

  _≈_ _≤_ : A → A → Set
  _≈_ = _≈′_
  _≤_ = _≤′_

  _+_ _*_ _-_ : A → A → A
  _+_ = _+′_
  _*_ = _*′_
  x - y = x + (-′ y)

  -_ : A → A
  -_ = -′_

  private
    F : IsField _≈′_ _+′_ _*′_ -′_ 0# 1#
    F = orderedField⇒field O

  open IsOrderedField O
  open IsEquivalence isEquivalence using (refl~; sym~; trans~)
  open OrderedFieldProperties O using (0≤x*x; ¬0≤-1)
  open FieldProperties F using (commutativeRing; square≈0)
  open import Algebra.Properties.Ring (CommutativeRing.ring commutativeRing) using (-0#≈0#)
  open RingTools commutativeRing using (module Solver)
  open Solver using (solve; _:+_; _:*_; :-_; _:-_; _:=_; con)

  infix 5 _+i_
  record ℂ : Set a where
    constructor _+i_
    field
      re : A   -- real part
      im : A   -- imaginary part
  open ℂ public

  infix 4 _≈ᶜ_
  record _≈ᶜ_ (z w : ℂ) : Set where
    constructor eqᶜ
    field
      re≈ : re z ≈ re w
      im≈ : im z ≈ im w
  open _≈ᶜ_ public

  ≈ᶜ-isEquivalence : IsEquivalence _≈ᶜ_
  ≈ᶜ-isEquivalence = record
    { refl~  = eqᶜ refl~ refl~
    ; sym~   = λ (eqᶜ p q) → eqᶜ (sym~ p) (sym~ q)
    ; trans~ = λ (eqᶜ p q) (eqᶜ p′ q′) → eqᶜ (trans~ p p′) (trans~ q q′) }

  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix  8 -ᶜ_

  _+ᶜ_ : ℂ → ℂ → ℂ
  (a +i b) +ᶜ (c +i d) = (a + c) +i (b + d)

  -ᶜ_ : ℂ → ℂ
  -ᶜ (a +i b) = (- a) +i (- b)

  _*ᶜ_ : ℂ → ℂ → ℂ
  (a +i b) *ᶜ (c +i d) = (a * c - b * d) +i (a * d + b * c)

  0ᶜ 1ᶜ iᶜ : ℂ
  0ᶜ = 0# +i 0#
  1ᶜ = 1# +i 0#
  iᶜ = 0# +i 1#      -- the imaginary unit

  -- i² = −1
  i*i≈-1 : iᶜ *ᶜ iᶜ ≈ᶜ -ᶜ 1ᶜ
  i*i≈-1 = eqᶜ (solve #1 (λ _ → con 0ℤ :* con 0ℤ :- con 1ℤ :* con 1ℤ := :- con 1ℤ) refl~ 0#)
              (solve #1 (λ _ → con 0ℤ :* con 1ℤ :+ con 1ℤ :* con 0ℤ := :- con 0ℤ) refl~ 0#)

  ----------------------------------------------------------------------
  -- The field laws.  Each one holds componentwise, by a polynomial
  -- identity in A that the ring solver checks.

  +ᶜ-cong : ∀ {z z′ w w′} → z ≈ᶜ z′ → w ≈ᶜ w′ → z +ᶜ w ≈ᶜ z′ +ᶜ w′
  +ᶜ-cong (eqᶜ p q) (eqᶜ p′ q′) = eqᶜ (+-congᶠ p p′) (+-congᶠ q q′)

  -ᶜ-cong : ∀ {z w} → z ≈ᶜ w → -ᶜ z ≈ᶜ -ᶜ w
  -ᶜ-cong (eqᶜ p q) = eqᶜ (-‿congᶠ p) (-‿congᶠ q)

  *ᶜ-cong : ∀ {z z′ w w′} → z ≈ᶜ z′ → w ≈ᶜ w′ → z *ᶜ w ≈ᶜ z′ *ᶜ w′
  *ᶜ-cong (eqᶜ p q) (eqᶜ p′ q′) =
    eqᶜ (+-congᶠ (*-congᶠ p p′) (-‿congᶠ (*-congᶠ q q′))) (+-congᶠ (*-congᶠ p q′) (*-congᶠ q p′))

  +ᶜ-assoc : ∀ z w u → (z +ᶜ w) +ᶜ u ≈ᶜ z +ᶜ (w +ᶜ u)
  +ᶜ-assoc (a +i b) (c +i d) (e +i f) = eqᶜ (+-assocᶠ a c e) (+-assocᶠ b d f)

  +ᶜ-comm : ∀ z w → z +ᶜ w ≈ᶜ w +ᶜ z
  +ᶜ-comm (a +i b) (c +i d) = eqᶜ (+-commᶠ a c) (+-commᶠ b d)

  +ᶜ-identityˡ : ∀ z → 0ᶜ +ᶜ z ≈ᶜ z
  +ᶜ-identityˡ (a +i b) = eqᶜ (+-identityˡᶠ a) (+-identityˡᶠ b)

  +ᶜ-inverseˡ : ∀ z → (-ᶜ z) +ᶜ z ≈ᶜ 0ᶜ
  +ᶜ-inverseˡ (a +i b) = eqᶜ (+-inverseˡᶠ a) (+-inverseˡᶠ b)

  *ᶜ-assoc : ∀ z w u → (z *ᶜ w) *ᶜ u ≈ᶜ z *ᶜ (w *ᶜ u)
  *ᶜ-assoc (a +i b) (c +i d) (e +i f) = eqᶜ
    (solve #6 (λ a b c d e f → (a :* c :- b :* d) :* e :- (a :* d :+ b :* c) :* f
                             := a :* (c :* e :- d :* f) :- b :* (c :* f :+ d :* e)) refl~ a b c d e f)
    (solve #6 (λ a b c d e f → (a :* c :- b :* d) :* f :+ (a :* d :+ b :* c) :* e
                             := a :* (c :* f :+ d :* e) :+ b :* (c :* e :- d :* f)) refl~ a b c d e f)

  *ᶜ-comm : ∀ z w → z *ᶜ w ≈ᶜ w *ᶜ z
  *ᶜ-comm (a +i b) (c +i d) = eqᶜ
    (solve #4 (λ a b c d → a :* c :- b :* d := c :* a :- d :* b) refl~ a b c d)
    (solve #4 (λ a b c d → a :* d :+ b :* c := c :* b :+ d :* a) refl~ a b c d)

  *ᶜ-identityˡ : ∀ z → 1ᶜ *ᶜ z ≈ᶜ z
  *ᶜ-identityˡ (a +i b) = eqᶜ
    (solve #2 (λ a b → con 1ℤ :* a :- con 0ℤ :* b := a) refl~ a b)
    (solve #2 (λ a b → con 1ℤ :* b :+ con 0ℤ :* a := b) refl~ a b)

  *ᶜ-distribˡ : ∀ z w u → z *ᶜ (w +ᶜ u) ≈ᶜ (z *ᶜ w) +ᶜ (z *ᶜ u)
  *ᶜ-distribˡ (a +i b) (c +i d) (e +i f) = eqᶜ
    (solve #6 (λ a b c d e f → a :* (c :+ e) :- b :* (d :+ f)
                             := (a :* c :- b :* d) :+ (a :* e :- b :* f)) refl~ a b c d e f)
    (solve #6 (λ a b c d e f → a :* (d :+ f) :+ b :* (c :+ e)
                             := (a :* d :+ b :* c) :+ (a :* f :+ b :* e)) refl~ a b c d e f)

  0ᶜ≉1ᶜ : ¬ (0ᶜ ≈ᶜ 1ᶜ)
  0ᶜ≉1ᶜ (eqᶜ p _) = 0≉1ᶠ p

  ----------------------------------------------------------------------
  -- Inverses.

  -- a² ≤ a² + b², since b² ≥ 0.
  private
    square≤sum : ∀ a b → (a * a) ≤ ((a * a) + (b * b))
    square≤sum a b = ≤-resp-≈ᶠ (+-identityˡᶠ (a * a)) (+-commᶠ (b * b) (a * a)) (+-mono-≤ᶠ (a * a) (0≤x*x b))

    -- a² + b² = 0 ⇒ a² = 0
    sum≈0⇒square≈0 : ∀ a b → ((a * a) + (b * b)) ≈ 0# → (a * a) ≈ 0#
    sum≈0⇒square≈0 a b e = ≤-antisymᶠ (≤-resp-≈ᶠ refl~ e (square≤sum a b)) (0≤x*x a)

  -- The "norm" a² + b² of a non-zero complex number is non-zero.
  norm : ℂ → A
  norm (a +i b) = a * a + b * b

  norm≉0 : ∀ z → ¬ (z ≈ᶜ 0ᶜ) → ¬ (norm z ≈ 0#)
  norm≉0 (a +i b) z≉0 e =
    square≈0 a (sum≈0⇒square≈0 a b e) λ a≈0 →
    square≈0 b (sum≈0⇒square≈0 b a (trans~ (+-commᶠ (b * b) (a * a)) e)) λ b≈0 →
    z≉0 (eqᶜ a≈0 b≈0)

  -- If m is an inverse of the norm, then (a·m) − (b·m) i is an inverse of
  -- a + bi:  (a + bi)(am − bm i) = (a² + b²) m + (−abm + bam) i = 1.
  private
    inverse-by-norm : ∀ a b m → ((a * a + b * b) * m) ≈ 1# → ((a +i b) *ᶜ ((a * m) +i (- (b * m)))) ≈ᶜ 1ᶜ
    inverse-by-norm a b m nm≈1 = eqᶜ
      (trans~ (solve #3 (λ a b m → a :* (a :* m) :- b :* (:- (b :* m)) := (a :* a :+ b :* b) :* m) refl~ a b m) nm≈1)
      (solve #3 (λ a b m → a :* (:- (b :* m)) :+ b :* (a :* m) := con 0ℤ) refl~ a b m)

  infix 9 _⁻¹ᶜ
  _⁻¹ᶜ : (z : ℂ) → ¬ (z ≈ᶜ 0ᶜ) → ℂ
  ((a +i b) ⁻¹ᶜ) z≉0 = (a * m) +i (- (b * m))
    where
      m : A
      m = proj₁ (*-inverseᶠ (norm (a +i b)) (norm≉0 (a +i b) z≉0))

  *ᶜ-inverse : ∀ z (z≉0 : ¬ (z ≈ᶜ 0ᶜ)) → z *ᶜ (z ⁻¹ᶜ) z≉0 ≈ᶜ 1ᶜ
  *ᶜ-inverse (a +i b) z≉0 =
    inverse-by-norm a b _ (proj₂ (*-inverseᶠ (norm (a +i b)) (norm≉0 (a +i b) z≉0)))

  -- ℂ is a field.
  ℂ-isField : IsField _≈ᶜ_ _+ᶜ_ _*ᶜ_ -ᶜ_ 0ᶜ 1ᶜ
  ℂ-isField = record
    { isEquivalence = ≈ᶜ-isEquivalence
    ; +-congᶠ = +ᶜ-cong ; *-congᶠ = *ᶜ-cong ; -‿congᶠ = -ᶜ-cong
    ; +-assocᶠ = +ᶜ-assoc ; +-commᶠ = +ᶜ-comm ; +-identityˡᶠ = +ᶜ-identityˡ ; +-inverseˡᶠ = +ᶜ-inverseˡ
    ; *-assocᶠ = *ᶜ-assoc ; *-commᶠ = *ᶜ-comm ; *-identityˡᶠ = *ᶜ-identityˡ ; distribˡᶠ = *ᶜ-distribˡ
    ; 0≉1ᶠ = 0ᶜ≉1ᶜ
    ; *-inverseᶠ = λ z z≉0 → (z ⁻¹ᶜ) z≉0 , *ᶜ-inverse z z≉0 }

  ----------------------------------------------------------------------
  -- A embeds in ℂ as the numbers a + 0i, preserving the operations.

  ι : A → ℂ
  ι a = a +i 0#

  ι-injective : ∀ {a b} → ι a ≈ᶜ ι b → a ≈ b
  ι-injective (eqᶜ p _) = p

  ι-cong : ∀ {a b} → a ≈ b → ι a ≈ᶜ ι b
  ι-cong p = eqᶜ p refl~

  ι-0 : ι 0# ≈ᶜ 0ᶜ
  ι-0 = eqᶜ refl~ refl~

  ι-1 : ι 1# ≈ᶜ 1ᶜ
  ι-1 = eqᶜ refl~ refl~

  ι-+ : ∀ a b → ι (a + b) ≈ᶜ ι a +ᶜ ι b
  ι-+ a b = eqᶜ refl~ (sym~ (+-identityˡᶠ 0#))

  ι-neg : ∀ a → ι (- a) ≈ᶜ -ᶜ ι a
  ι-neg a = eqᶜ refl~ (sym~ -0#≈0#)

  ι-* : ∀ a b → ι (a * b) ≈ᶜ ι a *ᶜ ι b
  ι-* a b = eqᶜ (solve #2 (λ a b → a :* b := a :* b :- con 0ℤ :* con 0ℤ) refl~ a b)
               (solve #2 (λ a b → con 0ℤ := a :* con 0ℤ :+ con 0ℤ :* b) refl~ a b)

  -- Every complex number is a + b·i with a, b in A.
  ℂ-decomposition : ∀ z → z ≈ᶜ ι (re z) +ᶜ ι (im z) *ᶜ iᶜ
  ℂ-decomposition (a +i b) = eqᶜ
    (solve #2 (λ a b → a := a :+ (b :* con 0ℤ :- con 0ℤ :* con 1ℤ)) refl~ a b)
    (solve #2 (λ a b → b := con 0ℤ :+ (b :* con 1ℤ :+ con 0ℤ :* con 0ℤ)) refl~ a b)

------------------------------------------------------------------------
-- 6.2 ℂ is not orderable
--
-- In an ordered field every square is non-negative and −1 is negative
-- (Section 4.4), so −1 is not a square.  Consequently a field in which
-- some element i satisfies i² = −1 admits no order at all: whatever
-- relation ≤ is chosen, the ordered-field axioms fail.

-- In an ordered field, −1 has no square root.
no-square-root-of-−1 : ∀ {a} {A : Set a} {_≈_ _≤_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A} →
                       IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1# → ∀ i → ¬ ((i * i) ≈ (- 1#))
no-square-root-of-−1 O i i*i≈-1 = ¬0≤-1 (≤-resp-≈ᶠ refl~ i*i≈-1 (0≤x*x i))
  where
    open IsOrderedField O
    open IsEquivalence isEquivalence using (refl~)
    open OrderedFieldProperties O using (0≤x*x; ¬0≤-1)

-- A structure with a square root of −1 is not an ordered field, for any
-- choice of order.
√-1⇒not-orderable : ∀ {a} {A : Set a} {_≈_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A} →
                    (i : A) → (i * i) ≈ (- 1#) →
                    (_≤_ : A → A → Set) → ¬ IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1#
√-1⇒not-orderable i i*i≈-1 _≤_ O = no-square-root-of-−1 O i i*i≈-1

-- The complex numbers over any ordered field are not orderable.
module _ {a : Level} {A : Set a} {_≈_ _≤_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A}
         (O : IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1#) where
  open Complex O using (ℂ; _≈ᶜ_; _+ᶜ_; _*ᶜ_; -ᶜ_; 0ᶜ; 1ᶜ; iᶜ; i*i≈-1)

  ℂ-not-orderable : (_≤ᶜ_ : ℂ → ℂ → Set) → ¬ IsOrderedField _≈ᶜ_ _≤ᶜ_ _+ᶜ_ _*ᶜ_ -ᶜ_ 0ᶜ 1ᶜ
  ℂ-not-orderable = √-1⇒not-orderable iᶜ i*i≈-1

------------------------------------------------------------------------
-- 6.3 Algebraic and transcendental numbers
--
-- An element x of a field K is *algebraic* when it is a root of a
-- non-zero polynomial with integer coefficients,
--
--     c₀ + c₁ x + ⋯ + cₙ xⁿ = 0      (c₀, …, cₙ ∈ ℤ, not all zero),
--
-- and *transcendental* otherwise.  The plan (Cantor's) is:
--
--   1. a non-zero polynomial of degree n has at most n roots in K, so
--      the roots of each polynomial can be listed;
--   2. the integer polynomials can be listed (they are finite lists of
--      integers, and ℤ is countable);
--   3. hence the algebraic elements can be listed: the j-th root of the
--      i-th polynomial, for all pairs (i , j) ∈ ℕ × ℕ;
--   4. so if K is not countable, some element of K is not algebraic.
--
-- The integers are interpreted in K by the homomorphism `fromℤ` above.
-- For "non-zero polynomial" to mean something in K, distinct integers
-- must stay distinct in K: K must have characteristic zero.  (In a field
-- with p elements, the non-zero polynomial p·x vanishes everywhere.)
-- Every ordered field has characteristic zero, which is proved below.

-- The length of a list, as one of our natural numbers.
len : ∀ {a} {X : Set a} → List X → ℕ
len []       = zero
len (_ ∷ xs) = suc (len xs)

CharacteristicZero : ∀ {a : Level} {K : Set a} {_≈_ : K → K → Set} {_+_ _*_ : K → K → K} { -_ : K → K } {0# 1# : K} →
                     IsField _≈_ _+_ _*_ -_ 0# 1# → Set
CharacteristicZero {_≈_ = _≈_} {0# = 0#} F = ∀ c → fromℤ c ≈ 0# → c Z.≈ 0ℤ
  where open RingTools (FieldProperties.commutativeRing F) using (fromℤ)

-- Integer polynomials, as lists of coefficients c₀ ∷ c₁ ∷ ⋯ ∷ cₙ ∷ [];
-- two of them are equal when their coefficients are equal integers.
ℤPoly : Set
ℤPoly = List ℤ

infix 4 _≋_
data _≋_ : ℤPoly → ℤPoly → Set where
  []  : [] ≋ []
  _∷_ : ∀ {c d p q} → c Z.≈ d → p ≋ q → (c ∷ p) ≋ (d ∷ q)

≋-refl : ∀ {p} → p ≋ p
≋-refl {[]}    = []
≋-refl {c ∷ p} = Z.≈-refl ∷ ≋-refl

≋-sym : ∀ {p q} → p ≋ q → q ≋ p
≋-sym []       = []
≋-sym (e ∷ es) = Z.≈-sym e ∷ ≋-sym es

≋-trans : ∀ {p q r} → p ≋ q → q ≋ r → p ≋ r
≋-trans []       []         = []
≋-trans (e ∷ es) (e′ ∷ es′) = Z.≈-trans e e′ ∷ ≋-trans es es′

ℤPoly-setoid : Setoid 0ℓ 0ℓ
ℤPoly-setoid = record
  { Carrier = ℤPoly ; _≈_ = _≋_
  ; isEquivalence = record { refl~ = ≋-refl ; sym~ = ≋-sym ; trans~ = ≋-trans } }

-- Step 2: the integer polynomials are countable.
--
-- A list of natural numbers of length k is coded by one natural number,
-- using the pairing ℕ ≅ ℕ × ℕ of Section 3.4 k times; a list of any
-- length is coded by the pair (length , code).
private
  unpair-onto : ∀ p → ∃[ n ] (Z.unpair n ≡ p)
  unpair-onto = Countable.complete Z.ℕ×ℕ-countable

  vec : ℕ → ℕ → List ℕ
  vec zero    m = []
  vec (suc k) m = proj₁ (Z.unpair m) ∷ vec k (proj₂ (Z.unpair m))

  vec-cons : ∀ a l m → vec (len l) m ≡ l → ∃[ n ] (Z.unpair n ≡ (a , m)) → ∃[ m′ ] (vec (suc (len l)) m′ ≡ a ∷ l)
  vec-cons a l m e (n , u) =
    n , ≡.cong₂ _∷_ (≡.cong proj₁ u) (≡.trans (≡.cong (λ q → vec (len l) (proj₂ q)) u) e)

  vec-complete : ∀ l → ∃[ m ] (vec (len l) m ≡ l)
  vec-complete []      = 0 , ≡.refl
  vec-complete (a ∷ l) = cons (vec-complete l)
    where
      cons : ∃[ m ] (vec (len l) m ≡ l) → ∃[ m′ ] (vec (suc (len l)) m′ ≡ a ∷ l)
      cons (m , e) = vec-cons a l m e (unpair-onto (a , m))

  lists : ℕ → List ℕ
  lists n = vec (proj₁ (Z.unpair n)) (proj₂ (Z.unpair n))

  lists-at : ∀ l m → vec (len l) m ≡ l → ∃[ n ] (Z.unpair n ≡ (len l , m)) → ∃[ n ] (lists n ≡ l)
  lists-at l m e (n , u) = n , ≡.trans (≡.cong (λ q → vec (proj₁ q) (proj₂ q)) u) e

  lists-complete : ∀ l → ∃[ n ] (lists n ≡ l)
  lists-complete l = at (vec-complete l)
    where
      at : ∃[ m ] (vec (len l) m ≡ l) → ∃[ n ] (lists n ≡ l)
      at (m , e) = lists-at l m e (unpair-onto (len l , m))

  -- ℤ is listed by the enumeration of Section 3.4.
  decode : ℕ → ℤ
  decode = Z.Enumerable.to Z.ℤ-enumerable

  code : ℤ → ℕ
  code = Z.Enumerable.from Z.ℤ-enumerable

  decode-code : ∀ p → map decode (map code p) ≋ p
  decode-code []      = []
  decode-code (c ∷ p) = Z.Enumerable.to∘from Z.ℤ-enumerable c ∷ decode-code p

-- The n-th integer polynomial.
polys : ℕ → ℤPoly
polys n = map decode (lists n)

polys-complete : ∀ p → ∃[ n ] (polys n ≋ p)
polys-complete p = at (lists-complete (map code p))
  where
    at : ∃[ n ] (lists n ≡ map code p) → ∃[ n ] (polys n ≋ p)
    at (n , e) = n , ≡.subst (λ l → map decode l ≋ p) (≡.sym e) (decode-code p)

ℤPoly-countable : Countable ℤPoly-setoid
ℤPoly-countable = record { list = polys ; complete = polys-complete }

module Algebraic {a : Level} {K : Set a} {_≈′_ : K → K → Set} {_+′_ _*′_ : K → K → K} { -′_ : K → K } {0# 1# : K}
                 (F : IsField _≈′_ _+′_ _*′_ -′_ 0# 1#) (char0 : CharacteristicZero F) where

  infix  4 _≈_
  infixl 6 _+_ _-_
  infixl 7 _*_
  infix  8 -_

  _≈_ : K → K → Set
  _≈_ = _≈′_

  _+_ _*_ _-_ : K → K → K
  _+_ = _+′_
  _*_ = _*′_
  x - y = x + (-′ y)

  -_ : K → K
  -_ = -′_

  open FieldProperties F using (commutativeRing; setoid; integral)
  open CommutativeRing commutativeRing using (refl; sym; trans; +-cong; +-congˡ; *-congˡ; +-identityʳ)
  open import Algebra.Properties.Ring (CommutativeRing.ring commutativeRing) using (x∙y⁻¹≈ε⇒x≈y)
  open RingTools commutativeRing using (fromℤ; fromℤ-cong; module Solver)
  open Solver using (solve; _:+_; _:*_; :-_; _:-_; _:=_; con)

  ----------------------------------------------------------------------
  -- Polynomials over K and synthetic division.

  Poly : Set a
  Poly = List K

  -- Horner evaluation: (c₀ ∷ c₁ ∷ ⋯)(x) = c₀ + x·(c₁ + x·(⋯)).
  eval : Poly → K → K
  eval []       x = 0#
  eval (c ∷ cs) x = c + x * eval cs x

  -- All coefficients are zero.
  Zero : Poly → Set a
  Zero p = All (_≈ 0#) p

  NonZero : Poly → Set a
  NonZero p = ¬ Zero p

  -- The quotient of p by x − r (synthetic division, Ruffini's rule):
  -- if p(x) = c + x·P(x) and P(x) = (x − r)·Q(x) + P(r), then
  --     p(x) = (x − r)·(P(r) + x·Q(x)) + p(r).
  quot : K → Poly → Poly
  quot r []           = []
  quot r (c ∷ [])     = []
  quot r (c ∷ d ∷ ds) = eval (d ∷ ds) r ∷ quot r (d ∷ ds)

  -- The division identity  p(x) = (x − r)·q(x) + p(r).
  divide : ∀ r p x → eval p x ≈ (x - r) * eval (quot r p) x + eval p r
  divide r []           x = solve #2 (λ x r → con 0ℤ := (x :- r) :* con 0ℤ :+ con 0ℤ) refl x r
  divide r (c ∷ [])     x = solve #3 (λ c x r → c :+ x :* con 0ℤ := (x :- r) :* con 0ℤ :+ (c :+ r :* con 0ℤ)) refl c x r
  divide r (c ∷ d ∷ ds) x =
    trans (+-congˡ (*-congˡ (divide r (d ∷ ds) x))) (step c x r (eval (quot r (d ∷ ds)) x) (eval (d ∷ ds) r))
    where
      step : ∀ c x r q s → c + x * ((x - r) * q + s) ≈ (x - r) * (s + x * q) + (c + r * s)
      step = solve #5 (λ c x r q s → c :+ x :* ((x :- r) :* q :+ s) := (x :- r) :* (s :+ x :* q) :+ (c :+ r :* s)) refl

  -- The degree drops by one.
  len-quot : ∀ r c cs → len (quot r (c ∷ cs)) ≡ len cs
  len-quot r c []       = ≡.refl
  len-quot r c (d ∷ ds) = ≡.cong suc (len-quot r d ds)

  -- If r is a root of p and the quotient is the zero polynomial, so is p.
  quot-zero : ∀ r p → Zero (quot r p) → eval p r ≈ 0# → Zero p
  quot-zero r []           _          _ = []
  quot-zero r (c ∷ [])     _          e = trans (solve #2 (λ c r → c := c :+ r :* con 0ℤ) refl c r) e ∷ []
  quot-zero r (c ∷ d ∷ ds) (s≈0 ∷ z) e = c≈0 ∷ quot-zero r (d ∷ ds) z s≈0
    where
      c≈0 : c ≈ 0#
      c≈0 = trans (trans (solve #2 (λ c r → c := c :+ r :* con 0ℤ) refl c r) (+-congˡ (*-congˡ (sym s≈0)))) e

  -- Roots of the quotient are roots of p ...
  quot-root : ∀ r p y → eval p r ≈ 0# → eval (quot r p) y ≈ 0# → eval p y ≈ 0#
  quot-root r p y pr qy =
    trans (divide r p y) (trans (+-cong (*-congˡ qy) pr) (solve #2 (λ y r → (y :- r) :* con 0ℤ :+ con 0ℤ := con 0ℤ) refl y r))

  -- ... and a root x of p satisfies (x − r)·q(x) = 0.
  root-of-product : ∀ r p x → eval p r ≈ 0# → eval p x ≈ 0# → (x - r) * eval (quot r p) x ≈ 0#
  root-of-product r p x pr px =
    trans (sym (trans (+-congˡ pr) (+-identityʳ ((x - r) * eval (quot r p) x)))) (trans (sym (divide r p x)) px)

  ----------------------------------------------------------------------
  -- Step 1: a non-zero polynomial with n + 1 coefficients (degree ≤ n)
  -- has at most n roots, and they can be listed.

  record Roots (p : Poly) : Set a where
    field
      roots    : List K
      bound    : len roots N.< len p                         -- at most deg p roots
      sound    : All (λ r → eval p r ≈ 0#) roots              -- they are roots
      complete : ∀ x → eval p x ≈ 0# → Any (x ≈_) roots       -- and every root is listed
  open Roots

  -- A root r of p together with the roots of p/(x − r) are all the roots
  -- of p, since K has no zero divisors.
  extend : ∀ c cs r → eval (c ∷ cs) r ≈ 0# → Roots (quot r (c ∷ cs)) → Roots (c ∷ cs)
  extend c cs r pr R = record
    { roots    = r ∷ roots R
    ; bound    = N.s≤s (≡.subst (λ m → len (roots R) N.< m) (len-quot r c cs) (bound R))
    ; sound    = pr ∷ All.map (λ {y} → quot-root r (c ∷ cs) y pr) (sound R)
    ; complete = λ x px → locate x (integral (x - r) (eval (quot r (c ∷ cs)) x) (root-of-product r (c ∷ cs) x pr px))
    }
    where
      locate : ∀ x → ((x - r) ≈ 0#) ⊎ (eval (quot r (c ∷ cs)) x ≈ 0#) → Any (x ≈_) (r ∷ roots R)
      locate x (inj₁ x-r≈0) = here (x∙y⁻¹≈ε⇒x≈y x r x-r≈0)
      locate x (inj₂ qx≈0)  = there (complete R x qx≈0)

  -- By induction on the number of coefficients.  Excluded middle decides
  -- whether p has a root at all, and if so provides one (it is applied
  -- to the Σ-type "there is an r with p(r) = 0").
  roots-of : ∀ n p → len p ≡ n → NonZero p → Roots p
  roots-of zero    []       _ nz = ⊥-elim (nz [])
  roots-of zero    (c ∷ cs) () _
  roots-of (suc n) []       () _
  roots-of (suc n) (c ∷ cs) e  nz = by-cases (excluded-middle (∃[ r ] (eval (c ∷ cs) r ≈ 0#)))
    where
      by-cases : (∃[ r ] (eval (c ∷ cs) r ≈ 0#)) ⊎ ¬ (∃[ r ] (eval (c ∷ cs) r ≈ 0#)) → Roots (c ∷ cs)
      by-cases (inj₂ none)     = record { roots = [] ; bound = N.s≤s N.z≤n ; sound = []
                                        ; complete = λ x px → ⊥-elim (none (x , px)) }
      by-cases (inj₁ (r , pr)) = extend c cs r pr
        (roots-of n (quot r (c ∷ cs)) (≡.trans (len-quot r c cs) (N.suc-injective e))
                  (λ z → nz (quot-zero r (c ∷ cs) z pr)))

  roots-of-poly : ∀ p → NonZero p → Roots p
  roots-of-poly p = roots-of (len p) p ≡.refl

  ----------------------------------------------------------------------
  -- Integer polynomials evaluated in K.

  ⟦_⟧ₚ : ℤPoly → Poly
  ⟦ p ⟧ₚ = map fromℤ p

  NonZeroℤ : ℤPoly → Set
  NonZeroℤ p = ¬ All (Z._≈ 0ℤ) p

  -- Characteristic zero: a non-zero integer polynomial stays non-zero in K.
  private
    unembed : ∀ p → Zero ⟦ p ⟧ₚ → All (Z._≈ 0ℤ) p
    unembed []      []       = []
    unembed (c ∷ p) (e ∷ es) = char0 c e ∷ unembed p es

  ⟦⟧-nonzero : ∀ p → NonZeroℤ p → NonZero ⟦ p ⟧ₚ
  ⟦⟧-nonzero p nz z = nz (unembed p z)

  eval-cong : ∀ {p q} → p ≋ q → ∀ x → eval ⟦ p ⟧ₚ x ≈ eval ⟦ q ⟧ₚ x
  eval-cong []       x = refl
  eval-cong (e ∷ es) x = +-cong (fromℤ-cong e) (*-congˡ (eval-cong es x))

  nonzero-cong : ∀ {p q} → p ≋ q → NonZeroℤ q → NonZeroℤ p
  nonzero-cong pq nz z = nz (move pq z)
    where
      move : ∀ {p q} → p ≋ q → All (Z._≈ 0ℤ) p → All (Z._≈ 0ℤ) q
      move []       []       = []
      move (e ∷ es) (z ∷ zs) = Z.≈-trans (Z.≈-sym e) z ∷ move es zs

  Algebraic : K → Set
  Algebraic x = Σ[ p ∈ ℤPoly ] (NonZeroℤ p × eval ⟦ p ⟧ₚ x ≈ 0#)

  Transcendental : K → Set
  Transcendental x = ¬ Algebraic x

  -- The algebraic elements, as a subset of K (a setoid in its own right).
  𝔸 : Set a
  𝔸 = Σ K Algebraic

  𝔸-setoid : Setoid a 0ℓ
  𝔸-setoid = record
    { Carrier = 𝔸 ; _≈_ = λ a b → proj₁ a ≈ proj₁ b
    ; isEquivalence = record { refl~ = refl ; sym~ = sym ; trans~ = trans } }

  -- 0 is algebraic: it is the root of the polynomial x.
  0-algebraic : Algebraic 0#
  0-algebraic = (0ℤ ∷ 1ℤ ∷ []) , nz
              , solve #1 (λ _ → con 0ℤ :+ con 0ℤ :* (con 1ℤ :+ con 0ℤ :* con 0ℤ) := con 0ℤ) refl 0#
    where
      1≉0 : ¬ (1ℤ Z.≈ 0ℤ)
      1≉0 (≈ᶻ ())
      nz : NonZeroℤ (0ℤ ∷ 1ℤ ∷ [])
      nz (_ ∷ e ∷ []) = 1≉0 e

  0𝔸 : 𝔸
  0𝔸 = 0# , 0-algebraic

  ----------------------------------------------------------------------
  -- Step 3: listing the algebraic elements.  The pair (i , j) is sent to
  -- the j-th root of the i-th integer polynomial (or to 0 when there is
  -- no such root).

  private
    tag : ∀ p → NonZeroℤ p → (rs : List K) → All (λ r → eval ⟦ p ⟧ₚ r ≈ 0#) rs → List 𝔸
    tag p nz []       []       = []
    tag p nz (r ∷ rs) (e ∷ es) = (r , p , nz , e) ∷ tag p nz rs es

    nth : List 𝔸 → ℕ → 𝔸
    nth []       _       = 0𝔸
    nth (a ∷ as) zero    = a
    nth (a ∷ as) (suc j) = nth as j

    roots-ℤ : ∀ p → NonZeroℤ p → Roots ⟦ p ⟧ₚ
    roots-ℤ p nz = roots-of-poly ⟦ p ⟧ₚ (⟦⟧-nonzero p nz)

    choose : ∀ p → Dec (NonZeroℤ p) → ℕ → 𝔸
    choose p (no _)    j = 0𝔸
    choose p (yes nz)  j = nth (tag p nz (roots (roots-ℤ p nz)) (sound (roots-ℤ p nz))) j

    algebraics-at : ℕ × ℕ → 𝔸
    algebraics-at (i , j) = choose (polys i) (decide (NonZeroℤ (polys i))) j

  algebraics : ℕ → 𝔸
  algebraics n = algebraics-at (Z.unpair n)

  private
    nth-complete : ∀ {x} p nz rs (es : All (λ r → eval ⟦ p ⟧ₚ r ≈ 0#) rs) →
                   Any (x ≈_) rs → ∃[ j ] (proj₁ (nth (tag p nz rs es) j) ≈ x)
    nth-complete p nz (r ∷ rs) (e ∷ es) (here x≈r) = zero , sym x≈r
    nth-complete p nz (r ∷ rs) (e ∷ es) (there a)  = next (nth-complete p nz rs es a)
      where
        next : ∃[ j ] (proj₁ (nth (tag p nz rs es) j) ≈ _) → ∃[ j ] (proj₁ (nth (tag p nz (r ∷ rs) (e ∷ es)) j) ≈ _)
        next (j , q) = suc j , q

    choose-complete : ∀ {x} p (d : Dec (NonZeroℤ p)) → NonZeroℤ p → eval ⟦ p ⟧ₚ x ≈ 0# →
                      ∃[ j ] (proj₁ (choose p d j) ≈ x)
    choose-complete     p (no ¬nz) nz _  = ⊥-elim (¬nz nz)
    choose-complete {x} p (yes nz) _  px =
      nth-complete p nz (roots (roots-ℤ p nz)) (sound (roots-ℤ p nz)) (complete (roots-ℤ p nz) x px)

    place : ∀ {x} i → ∃[ j ] (proj₁ (algebraics-at (i , j)) ≈ x) → ∃[ n ] (proj₁ (algebraics n) ≈ x)
    place {x} i (j , q) = at (unpair-onto (i , j))
      where
        at : ∃[ n ] (Z.unpair n ≡ (i , j)) → ∃[ n ] (proj₁ (algebraics n) ≈ x)
        at (n , u) = n , ≡.subst (λ ij → proj₁ (algebraics-at ij) ≈ x) (≡.sym u) q

  algebraics-complete : ∀ (a : 𝔸) → ∃[ n ] (proj₁ (algebraics n) ≈ proj₁ a)
  algebraics-complete (x , p , nz , px) = found (polys-complete p)
    where
      found : ∃[ i ] (polys i ≋ p) → ∃[ n ] (proj₁ (algebraics n) ≈ x)
      found (i , e) = place i (choose-complete (polys i) (decide (NonZeroℤ (polys i)))
                                               (nonzero-cong e nz) (trans (eval-cong e x) px))

  -- The algebraic elements of K form a countable set.
  algebraic-countable : Countable 𝔸-setoid
  algebraic-countable = record { list = algebraics ; complete = algebraics-complete }

  -- Step 4: transcendental elements exist in every uncountable field of
  -- characteristic zero.  If every element were algebraic, the list of
  -- algebraic elements would list all of K.
  transcendentals-exist : ¬ Countable setoid → ∃[ x ] Transcendental x
  transcendentals-exist uncountable = ¬∀⇒∃¬ λ all-algebraic →
    uncountable (record { list     = λ n → proj₁ (algebraics n)
                        ; complete = λ x → algebraics-complete (x , all-algebraic x) })

-- Every ordered field has characteristic zero: 1 + 1 + ⋯ + 1 > 0.
module OrderedCharacteristicZero {a : Level} {A : Set a} {_≈_ _≤_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A}
                                 (O : IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1#) where
  private
    F : IsField _≈_ _+_ _*_ -_ 0# 1#
    F = orderedField⇒field O

  open IsOrderedField O
  open IsEquivalence isEquivalence using (refl~; sym~; trans~)
  open OrderedFieldProperties O using (0≤1)
  open FieldProperties F using (commutativeRing)
  open import Algebra.Properties.Ring (CommutativeRing.ring commutativeRing) using (x∙y⁻¹≈ε⇒x≈y; +-identityʳ-unique)
  open RingTools commutativeRing using (nat; nat-suc; nat-+; fromℤ-def)

  nat-nonneg : ∀ n → 0# ≤ nat n
  nat-nonneg zero    = ≤-reflᶠ
  nat-nonneg (suc n) = ≤-resp-≈ᶠ refl~ (sym~ (nat-suc n)) (≤-transᶠ (nat-nonneg n) step)
    where
      step : nat n ≤ (1# + nat n)
      step = ≤-resp-≈ᶠ (+-identityˡᶠ (nat n)) refl~ (+-mono-≤ᶠ (nat n) 0≤1)

  nat-suc≉0 : ∀ n → ¬ (nat (suc n) ≈ 0#)
  nat-suc≉0 n e = 0≉1ᶠ (≤-antisymᶠ 0≤1 1≤0)
    where
      1≤0 : 1# ≤ 0#
      1≤0 = ≤-resp-≈ᶠ (+-identityˡᶠ 1#) (trans~ (+-commᶠ (nat n) 1#) (trans~ (sym~ (nat-suc n)) e))
                      (+-mono-≤ᶠ 1# (nat-nonneg n))

  private
    -- nat a = nat (a + k + 1) is impossible.
    no-gap : ∀ a k b → a N.+ suc k ≡ b → ¬ (nat a ≈ nat b)
    no-gap a k b e na≈nb = nat-suc≉0 k (+-identityʳ-unique (nat a) (nat (suc k))
      (trans~ (sym~ (nat-+ a (suc k))) (trans~ (≡.subst (λ m → nat (a N.+ suc k) ≈ nat m) e refl~) (sym~ na≈nb))))

  nat-injective : ∀ a b → nat a ≈ nat b → a ≡ b
  nat-injective a b e with N.compare a b
  ... | N.tri< (k , a<b) = ⊥-elim (no-gap a k b (≡.trans (N.+-suc a k) a<b) e)
  ... | N.tri≈ a≡b       = a≡b
  ... | N.tri> (k , b<a) = ⊥-elim (no-gap b k a (≡.trans (N.+-suc b k) b<a) (sym~ e))

  char0 : CharacteristicZero F
  char0 (a ⊖ b) e =
    ≈ᶻ (≡.trans (N.+-identityʳ a) (nat-injective a b (x∙y⁻¹≈ε⇒x≈y (nat a) (nat b) (trans~ (sym~ (fromℤ-def a b)) e))))

-- Section 6.3 for ordered fields, with no extra hypothesis: an
-- uncountable ordered field (such as ℝ) has transcendental elements.
module OrderedAlgebraic {a : Level} {A : Set a} {_≈_ _≤_ : A → A → Set} {_+_ _*_ : A → A → A} { -_ : A → A } {0# 1# : A}
                        (O : IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0# 1#) where
  open Algebraic (orderedField⇒field O) (OrderedCharacteristicZero.char0 O) public

------------------------------------------------------------------------
-- 6.4 Beyond the complex numbers: the quaternions
--
-- Can the construction of ℂ from ℝ be repeated?  Hamilton (1843) found
-- that one has to go up to four components: the quaternions
--
--     q = a + b i + c j + d k,
--
-- multiplied according to Hamilton's rules
--
--     i² = j² = k² = ijk = −1,
--
-- which imply  ij = k = −ji,  jk = i = −kj,  ki = j = −ik.  The price
-- is commutativity: ij ≠ ji.  The construction works over any
-- commutative ring; non-commutativity needs 1 ≠ −1 (characteristic
-- different from 2 — in characteristic 2 we would have k = −k).

module Quaternions {c : Level} (R : CommutativeRing c 0ℓ) where
  open CommutativeRing R
  open import Algebra.Properties.Ring ring using (-0#≈0#)
  open RingTools R using (module Solver)
  open Solver using (solve; _:+_; _:*_; :-_; _:-_; _:=_; con)

  -- a + b i + c j + d k
  record ℍ : Set c where
    constructor quat
    field
      q₀ q₁ q₂ q₃ : Carrier
  open ℍ public

  infix 4 _≈ʰ_
  record _≈ʰ_ (p q : ℍ) : Set where
    constructor eqʰ
    field
      e₀ : q₀ p ≈ q₀ q
      e₁ : q₁ p ≈ q₁ q
      e₂ : q₂ p ≈ q₂ q
      e₃ : q₃ p ≈ q₃ q
  open _≈ʰ_ public

  ≈ʰ-refl : ∀ {p} → p ≈ʰ p
  ≈ʰ-refl = eqʰ refl refl refl refl

  ≈ʰ-sym : ∀ {p q} → p ≈ʰ q → q ≈ʰ p
  ≈ʰ-sym (eqʰ a b c d) = eqʰ (sym a) (sym b) (sym c) (sym d)

  ≈ʰ-trans : ∀ {p q r} → p ≈ʰ q → q ≈ʰ r → p ≈ʰ r
  ≈ʰ-trans (eqʰ a b c d) (eqʰ a′ b′ c′ d′) = eqʰ (trans a a′) (trans b b′) (trans c c′) (trans d d′)

  infixl 7 _*ʰ_
  infix  8 -ʰ_

  -ʰ_ : ℍ → ℍ
  -ʰ (quat a b c d) = quat (- a) (- b) (- c) (- d)

  -- Hamilton's product, obtained by expanding (a₁ + b₁i + c₁j + d₁k)·
  -- (a₂ + b₂i + c₂j + d₂k) with the rules above.
  _*ʰ_ : ℍ → ℍ → ℍ
  quat a₁ b₁ c₁ d₁ *ʰ quat a₂ b₂ c₂ d₂ = quat
    (a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂)
    (a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂)
    (a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂)
    (a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂)

  *ʰ-cong : ∀ {p p′ q q′} → p ≈ʰ p′ → q ≈ʰ q′ → p *ʰ q ≈ʰ p′ *ʰ q′
  *ʰ-cong (eqʰ a b c d) (eqʰ a′ b′ c′ d′) = eqʰ
    (+-cong (+-cong (+-cong (*-cong a a′) (-‿cong (*-cong b b′))) (-‿cong (*-cong c c′))) (-‿cong (*-cong d d′)))
    (+-cong (+-cong (+-cong (*-cong a b′) (*-cong b a′)) (*-cong c d′)) (-‿cong (*-cong d c′)))
    (+-cong (+-cong (+-cong (*-cong a c′) (-‿cong (*-cong b d′))) (*-cong c a′)) (*-cong d b′))
    (+-cong (+-cong (+-cong (*-cong a d′) (*-cong b c′)) (-‿cong (*-cong c b′))) (*-cong d a′))

  1ʰ 𝐢 𝐣 𝐤 : ℍ
  1ʰ = quat 1# 0# 0# 0#
  𝐢  = quat 0# 1# 0# 0#
  𝐣  = quat 0# 0# 1# 0#
  𝐤  = quat 0# 0# 0# 1#

  -- Multiplying on the left by i, j and k permutes the components (with
  -- signs).  Each component is a polynomial identity checked by the
  -- solver (its constants con 0ℤ and con 1ℤ are 0 and 1 of R).
  𝐢*_ : ∀ q → 𝐢 *ʰ q ≈ʰ quat (- q₁ q) (q₀ q) (- q₃ q) (q₂ q)
  𝐢* quat a b c d = eqʰ
    (solve #4 (λ a b c d → con 0ℤ :* a :- con 1ℤ :* b :- con 0ℤ :* c :- con 0ℤ :* d := :- b) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* b :+ con 1ℤ :* a :+ con 0ℤ :* d :- con 0ℤ :* c := a) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* c :- con 1ℤ :* d :+ con 0ℤ :* a :+ con 0ℤ :* b := :- d) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* d :+ con 1ℤ :* c :- con 0ℤ :* b :+ con 0ℤ :* a := c) refl a b c d)

  𝐣*_ : ∀ q → 𝐣 *ʰ q ≈ʰ quat (- q₂ q) (q₃ q) (q₀ q) (- q₁ q)
  𝐣* quat a b c d = eqʰ
    (solve #4 (λ a b c d → con 0ℤ :* a :- con 0ℤ :* b :- con 1ℤ :* c :- con 0ℤ :* d := :- c) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* b :+ con 0ℤ :* a :+ con 1ℤ :* d :- con 0ℤ :* c := d) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* c :- con 0ℤ :* d :+ con 1ℤ :* a :+ con 0ℤ :* b := a) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* d :+ con 0ℤ :* c :- con 1ℤ :* b :+ con 0ℤ :* a := :- b) refl a b c d)

  𝐤*_ : ∀ q → 𝐤 *ʰ q ≈ʰ quat (- q₃ q) (- q₂ q) (q₁ q) (q₀ q)
  𝐤* quat a b c d = eqʰ
    (solve #4 (λ a b c d → con 0ℤ :* a :- con 0ℤ :* b :- con 0ℤ :* c :- con 1ℤ :* d := :- d) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* b :+ con 0ℤ :* a :+ con 0ℤ :* d :- con 1ℤ :* c := :- c) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* c :- con 0ℤ :* d :+ con 0ℤ :* a :+ con 1ℤ :* b := b) refl a b c d)
    (solve #4 (λ a b c d → con 0ℤ :* d :+ con 0ℤ :* c :- con 0ℤ :* b :+ con 1ℤ :* a := a) refl a b c d)

  private
    0≈-0 : 0# ≈ - 0#
    0≈-0 = sym -0#≈0#

  -- Hamilton's rules.
  i²≈-1 : 𝐢 *ʰ 𝐢 ≈ʰ -ʰ 1ʰ
  i²≈-1 = ≈ʰ-trans (𝐢* 𝐢) (eqʰ refl 0≈-0 refl 0≈-0)

  j²≈-1 : 𝐣 *ʰ 𝐣 ≈ʰ -ʰ 1ʰ
  j²≈-1 = ≈ʰ-trans (𝐣* 𝐣) (eqʰ refl 0≈-0 0≈-0 refl)

  k²≈-1 : 𝐤 *ʰ 𝐤 ≈ʰ -ʰ 1ʰ
  k²≈-1 = ≈ʰ-trans (𝐤* 𝐤) (eqʰ refl refl 0≈-0 0≈-0)

  ij≈k : 𝐢 *ʰ 𝐣 ≈ʰ 𝐤
  ij≈k = ≈ʰ-trans (𝐢* 𝐣) (eqʰ -0#≈0# refl -0#≈0# refl)

  ji≈-k : 𝐣 *ʰ 𝐢 ≈ʰ -ʰ 𝐤
  ji≈-k = ≈ʰ-trans (𝐣* 𝐢) (eqʰ refl 0≈-0 0≈-0 refl)

  jk≈i : 𝐣 *ʰ 𝐤 ≈ʰ 𝐢
  jk≈i = ≈ʰ-trans (𝐣* 𝐤) (eqʰ -0#≈0# refl refl -0#≈0#)

  kj≈-i : 𝐤 *ʰ 𝐣 ≈ʰ -ʰ 𝐢
  kj≈-i = ≈ʰ-trans (𝐤* 𝐣) (eqʰ refl refl 0≈-0 0≈-0)

  ki≈j : 𝐤 *ʰ 𝐢 ≈ʰ 𝐣
  ki≈j = ≈ʰ-trans (𝐤* 𝐢) (eqʰ -0#≈0# -0#≈0# refl refl)

  ik≈-j : 𝐢 *ʰ 𝐤 ≈ʰ -ʰ 𝐣
  ik≈-j = ≈ʰ-trans (𝐢* 𝐤) (eqʰ refl 0≈-0 refl 0≈-0)

  ijk≈-1 : (𝐢 *ʰ 𝐣) *ʰ 𝐤 ≈ʰ -ʰ 1ʰ
  ijk≈-1 = ≈ʰ-trans (*ʰ-cong ij≈k ≈ʰ-refl) k²≈-1

  -- Quaternion multiplication is not commutative (when 1 ≠ −1):
  -- ij = ji would give k = −k.
  ij≉ji : ¬ (1# ≈ - 1#) → ¬ (𝐢 *ʰ 𝐣 ≈ʰ 𝐣 *ʰ 𝐢)
  ij≉ji 1≉-1 ij≈ji = 1≉-1 (e₃ (≈ʰ-trans (≈ʰ-sym ij≈k) (≈ʰ-trans ij≈ji ji≈-k)))

  *ʰ-not-commutative : ¬ (1# ≈ - 1#) → ¬ (∀ p q → p *ʰ q ≈ʰ q *ʰ p)
  *ʰ-not-commutative 1≉-1 comm = ij≉ji 1≉-1 (comm 𝐢 𝐣)


------------------------------------------------------------------------
-- The complex numbers: ℂ = ℝ × ℝ
--
-- Everything above holds for any ordered field.  We now take the ordered
-- field ℝ of Chapter 5.  (The results are re-exported rather than
-- restated: restating their types would make Agda compare the
-- instantiated expressions by unfolding Dedekind cuts, which is slow.)

import Ch5Reals as R
open R using (ℝ; _≃_; 0ℝ; 1ℝ; ℝ-isOrderedField)

-- 6.1  ℂ is a field containing a copy of ℝ and a square root of −1,
-- and every complex number is a + b·i with a, b real.
module ComplexNumbers = Complex ℝ-isOrderedField
open ComplexNumbers public
  using (ℂ; _+i_; re; im; _≈ᶜ_; _+ᶜ_; _*ᶜ_; -ᶜ_; 0ᶜ; 1ᶜ; iᶜ; _⁻¹ᶜ; ι;
         ℂ-isField; i*i≈-1; ℂ-decomposition; *ᶜ-inverse)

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

-- 6.4  The real quaternions: multiplication is not commutative.
private
  module OFP = OrderedFieldProperties ℝ-isOrderedField

  -- In an ordered field 1 ≠ −1 (otherwise 0 ≤ 1 = −1).
  1≄-1 : ¬ (1ℝ ≃ R.-_ 1ℝ)
  1≄-1 e = OFP.¬0≤-1 (R.≤-resp-≃ R.≃-refl e OFP.0≤1)

module RealQuaternions = Quaternions OFP.commutativeRing
open RealQuaternions public using (ℍ; _≈ʰ_; _*ʰ_; 𝐢; 𝐣; 𝐤; ij≈k; ji≈-k)

quaternions-not-commutative : ¬ (∀ p q → p *ʰ q ≈ʰ q *ʰ p)
quaternions-not-commutative = RealQuaternions.*ʰ-not-commutative 1≄-1
