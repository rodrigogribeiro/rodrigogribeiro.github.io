------------------------------------------------------------------------
-- Chapter 4 — Rational numbers
--
--   4.1 Construction of the rational numbers
--   4.2 Operations on ℚ
--   4.3 The order relation and the countability of ℚ
--   4.4 ℚ as an ordered field
--
-- A rational number is an equivalence class of fractions a/b, with a, b
-- integers and b ≠ 0, where a/b ~ c/d when a·d = c·b.  Every class has a
-- representative with a positive denominator (multiply a/b by (−1)/(−1)
-- if needed), and we store fractions in that form: this makes the order
-- a/b ≤ c/d ⇔ a·d ≤ c·b valid without case analysis.  The general
-- fraction a/b with b ≠ 0 is available as `fraction`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Ch4Rationals where

open import Level using (Level; 0ℓ)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no; recompute)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl)
import Relation.Binary.Bundles as B
import Relation.Binary.Reasoning.Setoid

open import Ch1Preliminaries using (IsEquivalence; Setoid; Compatible₂)
import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
import Ch3Integers as Z
open Z using (ℤ; _⊖_; ⁺_; -[_]; 0ℤ; 1ℤ; Pos; NonNeg; ≈ᶻ; ≤ᶻ; <ᶻ)
  renaming (_≈_ to _≈ℤ_; _≤_ to _≤ℤ_; _<_ to _<ℤ_;
            _+_ to _+ℤ_; _*_ to _*ℤ_; -_ to -ℤ_)
open Z.ℤ-Solver using (solve; _:+_; _:*_; :-_; _:=_)

-- Integer constants inside solver expressions.
Z0 Z1 : ∀ {n} → Z.ℤ-Solver.Polynomial n
Z0 = Z.ℤ-Solver.con 0ℤ
Z1 = Z.ℤ-Solver.con 1ℤ

private
  module ZR = Z.≈-Reasoning

------------------------------------------------------------------------
-- 4.1 Construction of the rational numbers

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

-- n / d, for a positive natural denominator d = k + 1.
infix 7 _/suc_
_/suc_ : ℤ → ℕ → ℚ
n /suc k = frac n (⁺ suc k) (Z.⁺suc-pos k)

-- The embedding of ℤ: n as the class of n/1.
infix 8 ↑_
↑_ : ℤ → ℚ
↑ n = n /suc 0

0ℚ 1ℚ : ℚ
0ℚ = ↑ 0ℤ
1ℚ = ↑ 1ℤ

-- a/b ~ c/d  ⇔  a·d = c·b
infix 4 _≈_
record _≈_ (p q : ℚ) : Set where
  constructor ≈ᵠ
  field
    unwrap : num p *ℤ den q ≈ℤ num q *ℤ den p
open _≈_ public

≈-refl : ∀ {p} → p ≈ p
≈-refl = ≈ᵠ Z.≈-refl

≈-sym : ∀ {p q} → p ≈ q → q ≈ p
≈-sym (≈ᵠ e) = ≈ᵠ (Z.≈-sym e)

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

≈-reflexive : ∀ {p q} → p ≡ q → p ≈ q
≈-reflexive refl = ≈-refl

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record { refl~ = ≈-refl ; sym~ = ≈-sym ; trans~ = ≈-trans }

ℚ-setoid : Setoid 0ℓ 0ℓ
ℚ-setoid = record { Carrier = ℚ ; _≈_ = _≈_ ; isEquivalence = ≈-isEquivalence }

ℚ-setoidᴮ : B.Setoid 0ℓ 0ℓ
ℚ-setoidᴮ = record
  { Carrier = ℚ ; _≈_ = _≈_
  ; isEquivalence = record { refl = ≈-refl ; sym = ≈-sym ; trans = ≈-trans } }

module ≈-Reasoning = Relation.Binary.Reasoning.Setoid ℚ-setoidᴮ

_≟_ : (p q : ℚ) → Dec (p ≈ q)
p ≟ q with (num p *ℤ den q) Z.≟ (num q *ℤ den p)
... | yes e = yes (≈ᵠ e)
... | no ¬e = no λ { (≈ᵠ e) → ¬e e }

-- A fraction whose denominator is any non-zero integer, as in the book.
-- If the denominator is negative, both terms change sign.
fraction : (a b : ℤ) → ¬ (b ≈ℤ 0ℤ) → ℚ
fraction a b b≉0 with Z.compare b 0ℤ
... | Z.tri< b<0 = frac (-ℤ a) (-ℤ b) (Z.<-resp-≈ Z.-0≈0 Z.≈-refl (Z.neg-anti-< b<0))
... | Z.tri≈ b≈0 = ⊥-elim (b≉0 b≈0)
... | Z.tri> 0<b = frac a b 0<b

-- The class of a fraction is determined by the equation a·d = c·b.
fraction-≈ : ∀ a b (b≉0 : ¬ (b ≈ℤ 0ℤ)) → num (fraction a b b≉0) *ℤ b ≈ℤ a *ℤ den (fraction a b b≉0)
fraction-≈ a b b≉0 with Z.compare b 0ℤ
... | Z.tri< b<0 = solve #2 (λ a b → (:- a) :* b := a :* (:- b)) Z.≈-refl a b
... | Z.tri≈ b≈0 = ⊥-elim (b≉0 b≈0)
... | Z.tri> 0<b = Z.≈-refl

------------------------------------------------------------------------
-- 4.2 Operations on ℚ

infixl 6 _+_ _-_
infixl 7 _*_
infix  8 -_

-- As for ℤ, the operations are opaque: outside the proofs that unfold
-- them, rationals are manipulated only through the lemmas below.
opaque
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

opaque
  unfolding _+_ -_ _*_

  -- Well-definedness.
  +-cong : Compatible₂ ℚ-setoid _+_
  +-cong {frac a b _} {frac a′ b′ _} {frac c d _} {frac c′ d′ _} (≈ᵠ p) (≈ᵠ q) = ≈ᵠ (begin
    (a *ℤ d +ℤ c *ℤ b) *ℤ (b′ *ℤ d′)
      ≈⟨ solve #6 (λ a b c d b′ d′ → (a :* d :+ c :* b) :* (b′ :* d′)
                                    := (a :* b′) :* (d :* d′) :+ (c :* d′) :* (b :* b′)) Z.≈-refl a b c d b′ d′ ⟩
    (a *ℤ b′) *ℤ (d *ℤ d′) +ℤ (c *ℤ d′) *ℤ (b *ℤ b′)
      ≈⟨ Z.+-cong (Z.*-cong p (Z.≈-refl {d *ℤ d′})) (Z.*-cong q (Z.≈-refl {b *ℤ b′})) ⟩
    (a′ *ℤ b) *ℤ (d *ℤ d′) +ℤ (c′ *ℤ d) *ℤ (b *ℤ b′)
      ≈⟨ solve #6 (λ a′ b c′ d b′ d′ → (a′ :* b) :* (d :* d′) :+ (c′ :* d) :* (b :* b′)
                                      := (a′ :* d′ :+ c′ :* b′) :* (b :* d)) Z.≈-refl a′ b c′ d b′ d′ ⟩
    (a′ *ℤ d′ +ℤ c′ *ℤ b′) *ℤ (b *ℤ d) ∎)
    where open ZR

  -‿cong : ∀ {p q} → p ≈ q → - p ≈ - q
  -‿cong {frac a b _} {frac c d _} (≈ᵠ e) = ≈ᵠ (begin
    (-ℤ a) *ℤ d     ≈⟨ solve #2 (λ a d → (:- a) :* d := :- (a :* d)) Z.≈-refl a d ⟩
    -ℤ (a *ℤ d)     ≈⟨ Z.-‿cong e ⟩
    -ℤ (c *ℤ b)     ≈⟨ solve #2 (λ c b → :- (c :* b) := (:- c) :* b) Z.≈-refl c b ⟩
    (-ℤ c) *ℤ b     ∎)
    where open ZR

  *-cong : Compatible₂ ℚ-setoid _*_
  *-cong {frac a b _} {frac a′ b′ _} {frac c d _} {frac c′ d′ _} (≈ᵠ p) (≈ᵠ q) = ≈ᵠ (begin
    (a *ℤ c) *ℤ (b′ *ℤ d′)     ≈⟨ solve #4 (λ a c b′ d′ → (a :* c) :* (b′ :* d′) := (a :* b′) :* (c :* d′)) Z.≈-refl a c b′ d′ ⟩
    (a *ℤ b′) *ℤ (c *ℤ d′)     ≈⟨ Z.*-cong p q ⟩
    (a′ *ℤ b) *ℤ (c′ *ℤ d)     ≈⟨ solve #4 (λ a′ b c′ d → (a′ :* b) :* (c′ :* d) := (a′ :* c′) :* (b :* d)) Z.≈-refl a′ b c′ d ⟩
    (a′ *ℤ c′) *ℤ (b *ℤ d)     ∎)
    where open ZR

  ------------------------------------------------------------------------
  -- The field laws.  Each one is an identity between integers.

  +-assoc : ∀ p q r → (p + q) + r ≈ p + (q + r)
  +-assoc (frac a b _) (frac c d _) (frac e f _) = ≈ᵠ (solve #6
    (λ a b c d e f → ((a :* d :+ c :* b) :* f :+ e :* (b :* d)) :* (b :* (d :* f))
                   := (a :* (d :* f) :+ (c :* f :+ e :* d) :* b) :* ((b :* d) :* f))
    Z.≈-refl a b c d e f)

  +-comm : ∀ p q → p + q ≈ q + p
  +-comm (frac a b _) (frac c d _) = ≈ᵠ (solve #4
    (λ a b c d → (a :* d :+ c :* b) :* (d :* b) := (c :* b :+ a :* d) :* (b :* d)) Z.≈-refl a b c d)

  +-identityˡ : ∀ p → 0ℚ + p ≈ p
  +-identityˡ (frac a b _) = ≈ᵠ (solve #2
    (λ a b → (Z0 :* b :+ a :* Z1) :* b := a :* (Z1 :* b)) Z.≈-refl a b)

  +-identityʳ : ∀ p → p + 0ℚ ≈ p
  +-identityʳ p = ≈-trans (+-comm p 0ℚ) (+-identityˡ p)

  +-inverseˡ : ∀ p → (- p) + p ≈ 0ℚ
  +-inverseˡ (frac a b _) = ≈ᵠ (solve #2
    (λ a b → ((:- a) :* b :+ a :* b) :* Z1 := Z0 :* (b :* b)) Z.≈-refl a b)

  +-inverseʳ : ∀ p → p + (- p) ≈ 0ℚ
  +-inverseʳ p = ≈-trans (+-comm p (- p)) (+-inverseˡ p)

  *-assoc : ∀ p q r → (p * q) * r ≈ p * (q * r)
  *-assoc (frac a b _) (frac c d _) (frac e f _) = ≈ᵠ (solve #6
    (λ a b c d e f → ((a :* c) :* e) :* (b :* (d :* f)) := (a :* (c :* e)) :* ((b :* d) :* f))
    Z.≈-refl a b c d e f)

  *-comm : ∀ p q → p * q ≈ q * p
  *-comm (frac a b _) (frac c d _) = ≈ᵠ (solve #4
    (λ a b c d → (a :* c) :* (d :* b) := (c :* a) :* (b :* d)) Z.≈-refl a b c d)

  *-identityˡ : ∀ p → 1ℚ * p ≈ p
  *-identityˡ (frac a b _) = ≈ᵠ (solve #2
    (λ a b → (Z1 :* a) :* b := a :* (Z1 :* b)) Z.≈-refl a b)

  *-identityʳ : ∀ p → p * 1ℚ ≈ p
  *-identityʳ p = ≈-trans (*-comm p 1ℚ) (*-identityˡ p)

  *-distribˡ-+ : ∀ p q r → p * (q + r) ≈ p * q + p * r
  *-distribˡ-+ (frac a b _) (frac c d _) (frac e f _) = ≈ᵠ (solve #6
    (λ a b c d e f → (a :* (c :* f :+ e :* d)) :* ((b :* d) :* (b :* f))
                   := ((a :* c) :* (b :* f) :+ (a :* e) :* (b :* d)) :* (b :* (d :* f)))
    Z.≈-refl a b c d e f)

  *-distribʳ-+ : ∀ p q r → (q + r) * p ≈ q * p + r * p
  *-distribʳ-+ p q r = begin
    (q + r) * p     ≈⟨ *-comm (q + r) p ⟩
    p * (q + r)     ≈⟨ *-distribˡ-+ p q r ⟩
    p * q + p * r   ≈⟨ +-cong (*-comm p q) (*-comm p r) ⟩
    q * p + r * p   ∎
    where open ≈-Reasoning

  *-zeroˡ : ∀ p → 0ℚ * p ≈ 0ℚ
  *-zeroˡ (frac a b _) = ≈ᵠ (solve #2
    (λ a b → (Z0 :* a) :* Z1 := Z0 :* (Z1 :* b)) Z.≈-refl a b)

  *-zeroʳ : ∀ p → p * 0ℚ ≈ 0ℚ
  *-zeroʳ p = ≈-trans (*-comm p 0ℚ) (*-zeroˡ p)

------------------------------------------------------------------------
-- ℚ as a commutative ring of the standard library, and its ring solver.

module Ring where
  open import Algebra.Bundles using (CommutativeRing)

  ℚ-commutativeRing : CommutativeRing 0ℓ 0ℓ
  ℚ-commutativeRing = record
    { Carrier = ℚ ; _≈_ = _≈_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℚ ; 1# = 1ℚ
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

-- The solver for polynomial identities over ℚ (used in Chapter 5).  Its
-- coefficients are integers, computed with the transparent copies of the
-- operations on ℤ (Chapter 3), and mapped into ℚ by n ↦ n/1.
open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (AlmostCommutativeRing; fromCommutativeRing; _-Raw-AlmostCommutative⟶_)
import Algebra.Solver.Ring as RingSolver
open import Data.Maybe using (Maybe; just; nothing)
open Z.Coefficients using (_+ᶜ_; _*ᶜ_; -ᶜ_)

ℚ-almostCommutativeRing : AlmostCommutativeRing 0ℓ 0ℓ
ℚ-almostCommutativeRing = fromCommutativeRing Ring.ℚ-commutativeRing

↑-cong : ∀ {x y} → x ≈ℤ y → ↑ x ≈ ↑ y
↑-cong e = ≈ᵠ (Z.*-cong e (Z.≈-refl {1ℤ}))

opaque
  unfolding _+_ -_ _*_

  ↑-+ : ∀ x y → ↑ (x +ᶜ y) ≈ ↑ x + ↑ y
  ↑-+ x y = ≈ᵠ (begin
    (x +ᶜ y) *ℤ (1ℤ *ℤ 1ℤ)          ≈⟨ Z.*-cong (Z.+ᶜ≈+ x y) (Z.≈-refl {1ℤ *ℤ 1ℤ}) ⟩
    (x +ℤ y) *ℤ (1ℤ *ℤ 1ℤ)          ≈⟨ solve #2 (λ x y → (x :+ y) :* (Z1 :* Z1) := (x :* Z1 :+ y :* Z1) :* Z1) Z.≈-refl x y ⟩
    (x *ℤ 1ℤ +ℤ y *ℤ 1ℤ) *ℤ 1ℤ      ∎)
    where open ZR

  ↑-* : ∀ x y → ↑ (x *ᶜ y) ≈ ↑ x * ↑ y
  ↑-* x y = ≈ᵠ (begin
    (x *ᶜ y) *ℤ (1ℤ *ℤ 1ℤ)          ≈⟨ Z.*-cong (Z.*ᶜ≈* x y) (Z.≈-refl {1ℤ *ℤ 1ℤ}) ⟩
    (x *ℤ y) *ℤ (1ℤ *ℤ 1ℤ)          ≈⟨ solve #2 (λ x y → (x :* y) :* (Z1 :* Z1) := (x :* y) :* Z1) Z.≈-refl x y ⟩
    (x *ℤ y) *ℤ 1ℤ                  ∎)
    where open ZR

  ↑-neg : ∀ x → ↑ (-ᶜ x) ≈ - ↑ x
  ↑-neg x = ≈ᵠ (Z.*-cong (Z.-ᶜ≈- x) (Z.≈-refl {1ℤ}))

integers⟶ℚ : Z.Coefficients.rawRing -Raw-AlmostCommutative⟶ ℚ-almostCommutativeRing
integers⟶ℚ = record
  { ⟦_⟧ = ↑_ ; +-homo = ↑-+ ; *-homo = ↑-* ; -‿homo = ↑-neg ; 0-homo = ≈-refl ; 1-homo = ≈-refl }

private
  coeff≟ : ∀ k l → Maybe (↑ k ≈ ↑ l)
  coeff≟ k l with k Z.≟ l
  ... | yes e = just (↑-cong e)
  ... | no _  = nothing

module ℚ-Solver = RingSolver Z.Coefficients.rawRing ℚ-almostCommutativeRing integers⟶ℚ coeff≟

------------------------------------------------------------------------
-- The multiplicative inverse of a non-zero rational.

-- p ≈ 0 exactly when its numerator is 0.
≈0⇒num≈0 : ∀ {p} → p ≈ 0ℚ → num p ≈ℤ 0ℤ
≈0⇒num≈0 {frac a b _} (≈ᵠ e) = Z.≈-trans (Z.≈-sym (Z.*-identityʳ a)) (Z.≈-trans e (Z.*-zeroˡ b))

num≈0⇒≈0 : ∀ {p} → num p ≈ℤ 0ℤ → p ≈ 0ℚ
num≈0⇒≈0 {frac a b _} e = ≈ᵠ (Z.≈-trans (Z.*-cong e (Z.≈-refl {1ℤ})) (Z.≈-trans (Z.*-zeroˡ 1ℤ) (Z.≈-sym (Z.*-zeroˡ b))))

opaque
  unfolding _+_ -_ _*_

  -- The inverse of a/b (a ≠ 0) is b/a, normalised to a positive
  -- denominator; the sign of a is passed explicitly as a comparison result.
  private
    inverse : (a b : ℤ) → .(Pos b) → Z.Tri a 0ℤ → ¬ (a ≈ℤ 0ℤ) → ℚ
    inverse a b b>0 (Z.tri< a<0) _   = frac (-ℤ b) (-ℤ a) (Z.<-resp-≈ Z.-0≈0 Z.≈-refl (Z.neg-anti-< a<0))
    inverse a b b>0 (Z.tri≈ a≈0) a≉0 = ⊥-elim (a≉0 a≈0)
    inverse a b b>0 (Z.tri> 0<a) _   = frac b a 0<a

    inverse-correct : ∀ a b .(b>0 : Pos b) t a≉0 → frac a b b>0 * inverse a b b>0 t a≉0 ≈ 1ℚ
    inverse-correct a b b>0 (Z.tri< a<0) _ = ≈ᵠ (solve #2 (λ a b → (a :* (:- b)) :* Z1 := Z1 :* (b :* (:- a))) Z.≈-refl a b)
    inverse-correct a b b>0 (Z.tri≈ a≈0) a≉0 = ⊥-elim (a≉0 a≈0)
    inverse-correct a b b>0 (Z.tri> 0<a) _ = ≈ᵠ (solve #2 (λ a b → (a :* b) :* Z1 := Z1 :* (b :* a)) Z.≈-refl a b)

infix 9 _⁻¹
_⁻¹ : (p : ℚ) → {¬ (p ≈ 0ℚ)} → ℚ
_⁻¹ (frac a b b>0) {p≉0} = inverse a b b>0 (Z.compare a 0ℤ) (λ a≈0 → p≉0 (num≈0⇒≈0 a≈0))

*-inverseʳ : ∀ p {p≉0 : ¬ (p ≈ 0ℚ)} → p * (_⁻¹ p {p≉0}) ≈ 1ℚ
*-inverseʳ (frac a b b>0) {p≉0} =
  ≡.subst (λ r → frac a b b>0 * r ≈ 1ℚ) (≡.sym ⁻¹-def)
          (inverse-correct a b b>0 (Z.compare a 0ℤ) a≉0)
  where
    -- Unfolding _⁻¹ by its defining equation (cheap), rather than
    -- letting the type checker reduce the product (expensive).
    a≉0 : ¬ (a ≈ℤ 0ℤ)
    a≉0 a≈0 = p≉0 (num≈0⇒≈0 a≈0)
    ⁻¹-def : _⁻¹ (frac a b b>0) {p≉0} ≡ inverse a b b>0 (Z.compare a 0ℤ) a≉0
    ⁻¹-def = refl

*-inverseˡ : ∀ p {p≉0 : ¬ (p ≈ 0ℚ)} → (_⁻¹ p {p≉0}) * p ≈ 1ℚ
*-inverseˡ p {p≉0} = ≈-trans (*-comm (_⁻¹ p {p≉0}) p) (*-inverseʳ p {p≉0})

-- ℚ is a field: 0 ≠ 1, and every non-zero element is invertible.
0≉1 : ¬ (0ℚ ≈ 1ℚ)
0≉1 (≈ᵠ e) = N.zero≢suc (Z.⁺-injective
  (Z.≈-trans (Z.≈-sym (Z.*-zeroˡ 1ℤ)) (Z.≈-trans e (Z.*-identityʳ 1ℤ))))

------------------------------------------------------------------------
-- 4.3 The order relation on ℚ
--
-- With positive denominators,  a/b ≤ c/d  ⇔  a·d ≤ c·b.

infix 4 _≤_ _<_ _≥_ _>_

record _≤_ (p q : ℚ) : Set where
  constructor ≤ᵠ
  field
    unwrap≤ : num p *ℤ den q ≤ℤ num q *ℤ den p
open _≤_ public

record _<_ (p q : ℚ) : Set where
  constructor <ᵠ
  field
    unwrap< : num p *ℤ den q <ℤ num q *ℤ den p
open _<_ public

_≥_ _>_ : ℚ → ℚ → Set
p ≥ q = q ≤ p
p > q = q < p

private
  pos⇒nonneg : ∀ {x} → Pos x → NonNeg x
  pos⇒nonneg = Z.<⇒≤

  -- The denominators of two rationals, multiplied, are positive.
  dd>0 : ∀ p q → Pos (den p *ℤ den q)
  dd>0 p q = Z.pos*pos (den>0 p) (den>0 q)

-- The order is well defined on classes.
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

<-resp-≈ : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → p < q → p′ < q′
<-resp-≈ {p@(frac a b _)} {p′@(frac a′ b′ _)} {q@(frac c d _)} {q′@(frac c′ d′ _)} (≈ᵠ e₁) (≈ᵠ e₂) (<ᵠ lt) =
  <ᵠ (Z.*-cancelʳ-<-pos (dd>0 p q) (Z.<-resp-≈ l r (Z.*-monoʳ-<-pos (dd>0 p′ q′) lt)))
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

≤-reflexive : ∀ {p q} → p ≈ q → p ≤ q
≤-reflexive (≈ᵠ e) = ≤ᵠ (Z.≤-reflexive e)

≤-refl : ∀ {p} → p ≤ p
≤-refl = ≤-reflexive ≈-refl

≤-antisym : ∀ {p q} → p ≤ q → q ≤ p → p ≈ q
≤-antisym (≤ᵠ p) (≤ᵠ q) = ≈ᵠ (Z.≤-antisym p q)

≤-total : ∀ p q → p ≤ q ⊎ q ≤ p
≤-total p q with Z.≤-total (num p *ℤ den q) (num q *ℤ den p)
... | inj₁ le = inj₁ (≤ᵠ le)
... | inj₂ ge = inj₂ (≤ᵠ ge)

_≤?_ : (p q : ℚ) → Dec (p ≤ q)
p ≤? q with (num p *ℤ den q) Z.≤? (num q *ℤ den p)
... | yes le = yes (≤ᵠ le)
... | no ¬le = no λ { (≤ᵠ le) → ¬le le }

_<?_ : (p q : ℚ) → Dec (p < q)
p <? q with (num p *ℤ den q) Z.<? (num q *ℤ den p)
... | yes lt = yes (<ᵠ lt)
... | no ¬lt = no λ { (<ᵠ lt) → ¬lt lt }

-- Transitivity: from a·d ≤ c·b and c·f ≤ e·d, multiply by f and by b,
-- chain, and cancel the (positive) middle denominator d.
≤-trans : ∀ {p q r} → p ≤ q → q ≤ r → p ≤ r
≤-trans {p@(frac a b _)} {q@(frac c d _)} {r@(frac e f _)} (≤ᵠ h₁) (≤ᵠ h₂) =
  ≤ᵠ (Z.*-cancelʳ-≤-pos (den>0 q) (Z.≤-resp-≈ l rr chain))
  where
    chain : (a *ℤ d) *ℤ f ≤ℤ (e *ℤ d) *ℤ b
    chain = Z.≤-trans (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (den>0 r)) h₁)
              (Z.≤-resp-≈ (solve #3 (λ c f b → (c :* f) :* b := (c :* b) :* f) Z.≈-refl c f b) Z.≈-refl
                (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (den>0 p)) h₂))
    l : (a *ℤ d) *ℤ f ≈ℤ (a *ℤ f) *ℤ d
    l = solve #3 (λ a d f → (a :* d) :* f := (a :* f) :* d) Z.≈-refl a d f
    rr : (e *ℤ d) *ℤ b ≈ℤ (e *ℤ b) *ℤ d
    rr = solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b

<⇒≤ : ∀ {p q} → p < q → p ≤ q
<⇒≤ (<ᵠ lt) = ≤ᵠ (Z.<⇒≤ lt)

<-irrefl : ∀ {p} → ¬ (p < p)
<-irrefl (<ᵠ lt) = Z.<-irrefl lt

<-trans : ∀ {p q r} → p < q → q < r → p < r
<-trans {p@(frac a b _)} {q@(frac c d _)} {r@(frac e f _)} (<ᵠ h₁) (<ᵠ h₂) =
  <ᵠ (Z.*-cancelʳ-<-pos (den>0 q) (Z.<-resp-≈ l rr chain))
  where
    chain : (a *ℤ d) *ℤ f <ℤ (e *ℤ d) *ℤ b
    chain = Z.<-trans (Z.*-monoʳ-<-pos (den>0 r) h₁)
              (Z.<-resp-≈ (solve #3 (λ c f b → (c :* f) :* b := (c :* b) :* f) Z.≈-refl c f b) Z.≈-refl
                (Z.*-monoʳ-<-pos (den>0 p) h₂))
    l : (a *ℤ d) *ℤ f ≈ℤ (a *ℤ f) *ℤ d
    l = solve #3 (λ a d f → (a :* d) :* f := (a :* f) :* d) Z.≈-refl a d f
    rr : (e *ℤ d) *ℤ b ≈ℤ (e *ℤ b) *ℤ d
    rr = solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b

≤-<-trans : ∀ {p q r} → p ≤ q → q < r → p < r
≤-<-trans {p@(frac a b _)} {q@(frac c d _)} {r@(frac e f _)} (≤ᵠ h₁) (<ᵠ h₂) =
  <ᵠ (Z.*-cancelʳ-<-pos (den>0 q) (Z.<-resp-≈ l rr chain))
  where
    chain : (a *ℤ d) *ℤ f <ℤ (e *ℤ d) *ℤ b
    chain = Z.≤-<-trans (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (den>0 r)) h₁)
              (Z.<-resp-≈ (solve #3 (λ c f b → (c :* f) :* b := (c :* b) :* f) Z.≈-refl c f b) Z.≈-refl
                (Z.*-monoʳ-<-pos (den>0 p) h₂))
    l : (a *ℤ d) *ℤ f ≈ℤ (a *ℤ f) *ℤ d
    l = solve #3 (λ a d f → (a :* d) :* f := (a :* f) :* d) Z.≈-refl a d f
    rr : (e *ℤ d) *ℤ b ≈ℤ (e *ℤ b) *ℤ d
    rr = solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b

<-≤-trans : ∀ {p q r} → p < q → q ≤ r → p < r
<-≤-trans {p@(frac a b _)} {q@(frac c d _)} {r@(frac e f _)} (<ᵠ h₁) (≤ᵠ h₂) =
  <ᵠ (Z.*-cancelʳ-<-pos (den>0 q) (Z.<-resp-≈ l rr chain))
  where
    chain : (a *ℤ d) *ℤ f <ℤ (e *ℤ d) *ℤ b
    chain = Z.<-≤-trans (Z.*-monoʳ-<-pos (den>0 r) h₁)
              (Z.≤-resp-≈ (solve #3 (λ c f b → (c :* f) :* b := (c :* b) :* f) Z.≈-refl c f b) Z.≈-refl
                (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (den>0 p)) h₂))
    l : (a *ℤ d) *ℤ f ≈ℤ (a *ℤ f) *ℤ d
    l = solve #3 (λ a d f → (a :* d) :* f := (a :* f) :* d) Z.≈-refl a d f
    rr : (e *ℤ d) *ℤ b ≈ℤ (e *ℤ b) *ℤ d
    rr = solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b

≤⇒≯ : ∀ {p q} → p ≤ q → ¬ (q < p)
≤⇒≯ p≤q q<p = <-irrefl (≤-<-trans p≤q q<p)

-- Trichotomy.
data Tri (p q : ℚ) : Set where
  tri< : p < q → Tri p q
  tri≈ : p ≈ q → Tri p q
  tri> : q < p → Tri p q

compare : ∀ p q → Tri p q
compare p q with Z.compare (num p *ℤ den q) (num q *ℤ den p)
... | Z.tri< lt = tri< (<ᵠ lt)
... | Z.tri≈ e  = tri≈ (≈ᵠ e)
... | Z.tri> gt = tri> (<ᵠ gt)

≮⇒≥ : ∀ {p q} → ¬ (p < q) → q ≤ p
≮⇒≥ {p} {q} ¬p<q with compare p q
... | tri< p<q = ⊥-elim (¬p<q p<q)
... | tri≈ p≈q = ≤-reflexive (≈-sym p≈q)
... | tri> q<p = <⇒≤ q<p

≰⇒> : ∀ {p q} → ¬ (p ≤ q) → q < p
≰⇒> {p} {q} ¬p≤q with compare p q
... | tri< p<q = ⊥-elim (¬p≤q (<⇒≤ p<q))
... | tri≈ p≈q = ⊥-elim (¬p≤q (≤-reflexive p≈q))
... | tri> q<p = q<p

opaque
  unfolding _+_ -_ _*_

  -- Compatibility of the order with addition.
  +-monoˡ-≤ : ∀ r {p q} → p ≤ q → p + r ≤ q + r
  +-monoˡ-≤ r@(frac e f _) {frac a b _} {frac c d _} (≤ᵠ h) =
    ≤ᵠ (Z.≤-resp-≈ (Z.≈-sym L) (Z.≈-sym R) (Z.+-monoˡ-≤ X (Z.*-monoʳ-≤-nonneg ff≥0 h)))
    where
      X : ℤ
      X = (e *ℤ b) *ℤ (d *ℤ f)
      ff≥0 : NonNeg (f *ℤ f)
      ff≥0 = pos⇒nonneg (Z.pos*pos (den>0 r) (den>0 r))
      L : (a *ℤ f +ℤ e *ℤ b) *ℤ (d *ℤ f) ≈ℤ (a *ℤ d) *ℤ (f *ℤ f) +ℤ X
      L = solve #5 (λ a b d e f → (a :* f :+ e :* b) :* (d :* f) := (a :* d) :* (f :* f) :+ (e :* b) :* (d :* f)) Z.≈-refl a b d e f
      R : (c *ℤ f +ℤ e *ℤ d) *ℤ (b *ℤ f) ≈ℤ (c *ℤ b) *ℤ (f *ℤ f) +ℤ X
      R = solve #5 (λ b c d e f → (c :* f :+ e :* d) :* (b :* f) := (c :* b) :* (f :* f) :+ (e :* b) :* (d :* f)) Z.≈-refl b c d e f

  +-monoʳ-≤ : ∀ r {p q} → p ≤ q → r + p ≤ r + q
  +-monoʳ-≤ r {p} {q} p≤q = ≤-resp-≈ (+-comm p r) (+-comm q r) (+-monoˡ-≤ r p≤q)

  +-mono-≤ : ∀ {p p′ q q′} → p ≤ p′ → q ≤ q′ → p + q ≤ p′ + q′
  +-mono-≤ {p} {p′} {q} {q′} h₁ h₂ = ≤-trans (+-monoˡ-≤ q h₁) (+-monoʳ-≤ p′ h₂)

  +-monoˡ-< : ∀ r {p q} → p < q → p + r < q + r
  +-monoˡ-< r@(frac e f _) {frac a b _} {frac c d _} (<ᵠ h) =
    <ᵠ (Z.<-resp-≈ (Z.≈-sym L) (Z.≈-sym R) (Z.+-monoˡ-< X (Z.*-monoʳ-<-pos ff>0 h)))
    where
      X : ℤ
      X = (e *ℤ b) *ℤ (d *ℤ f)
      ff>0 : Pos (f *ℤ f)
      ff>0 = Z.pos*pos (den>0 r) (den>0 r)
      L : (a *ℤ f +ℤ e *ℤ b) *ℤ (d *ℤ f) ≈ℤ (a *ℤ d) *ℤ (f *ℤ f) +ℤ X
      L = solve #5 (λ a b d e f → (a :* f :+ e :* b) :* (d :* f) := (a :* d) :* (f :* f) :+ (e :* b) :* (d :* f)) Z.≈-refl a b d e f
      R : (c *ℤ f +ℤ e *ℤ d) *ℤ (b *ℤ f) ≈ℤ (c *ℤ b) *ℤ (f *ℤ f) +ℤ X
      R = solve #5 (λ b c d e f → (c :* f :+ e :* d) :* (b :* f) := (c :* b) :* (f :* f) :+ (e :* b) :* (d :* f)) Z.≈-refl b c d e f

  +-monoʳ-< : ∀ r {p q} → p < q → r + p < r + q
  +-monoʳ-< r {p} {q} p<q = <-resp-≈ (+-comm p r) (+-comm q r) (+-monoˡ-< r p<q)

  -- Negation reverses the order.
  neg-anti-≤ : ∀ {p q} → p ≤ q → - q ≤ - p
  neg-anti-≤ {frac a b _} {frac c d _} (≤ᵠ h) =
    ≤ᵠ (Z.≤-resp-≈ (solve #2 (λ c b → :- (c :* b) := (:- c) :* b) Z.≈-refl c b)
                   (solve #2 (λ a d → :- (a :* d) := (:- a) :* d) Z.≈-refl a d)
                   (Z.neg-anti-≤ h))

  neg-anti-< : ∀ {p q} → p < q → - q < - p
  neg-anti-< {frac a b _} {frac c d _} (<ᵠ h) =
    <ᵠ (Z.<-resp-≈ (solve #2 (λ c b → :- (c :* b) := (:- c) :* b) Z.≈-refl c b)
                   (solve #2 (λ a d → :- (a :* d) := (:- a) :* d) Z.≈-refl a d)
                   (Z.neg-anti-< h))

-- Positive rationals: 0 < a/b exactly when 0 < a.
0<⇒num>0 : ∀ {p} → 0ℚ < p → Pos (num p)
0<⇒num>0 {frac a b _} (<ᵠ h) = Z.<-resp-≈ (Z.*-zeroˡ b) (Z.*-identityʳ a) h

num>0⇒0< : ∀ {p} → Pos (num p) → 0ℚ < p
num>0⇒0< {frac a b _} h = <ᵠ (Z.<-resp-≈ (Z.≈-sym (Z.*-zeroˡ b)) (Z.≈-sym (Z.*-identityʳ a)) h)

0≤⇒num≥0 : ∀ {p} → 0ℚ ≤ p → NonNeg (num p)
0≤⇒num≥0 {frac a b _} (≤ᵠ h) = Z.≤-resp-≈ (Z.*-zeroˡ b) (Z.*-identityʳ a) h

num≥0⇒0≤ : ∀ {p} → NonNeg (num p) → 0ℚ ≤ p
num≥0⇒0≤ {frac a b _} h = ≤ᵠ (Z.≤-resp-≈ (Z.≈-sym (Z.*-zeroˡ b)) (Z.≈-sym (Z.*-identityʳ a)) h)

opaque
  unfolding _+_ -_ _*_

  -- Compatibility of the order with multiplication.
  *-monoʳ-≤-nonneg : ∀ {r} → 0ℚ ≤ r → ∀ {p q} → p ≤ q → p * r ≤ q * r
  *-monoʳ-≤-nonneg {r@(frac e f _)} 0≤r {frac a b _} {frac c d _} (≤ᵠ h) =
    ≤ᵠ (Z.≤-resp-≈ (solve #4 (λ a d e f → (a :* d) :* (e :* f) := (a :* e) :* (d :* f)) Z.≈-refl a d e f)
                   (solve #4 (λ c b e f → (c :* b) :* (e :* f) := (c :* e) :* (b :* f)) Z.≈-refl c b e f)
                   (Z.*-monoʳ-≤-nonneg (Z.nonneg*nonneg (0≤⇒num≥0 0≤r) (pos⇒nonneg (den>0 r))) h))

  *-monoʳ-<-pos : ∀ {r} → 0ℚ < r → ∀ {p q} → p < q → p * r < q * r
  *-monoʳ-<-pos {r@(frac e f _)} 0<r {frac a b _} {frac c d _} (<ᵠ h) =
    <ᵠ (Z.<-resp-≈ (solve #4 (λ a d e f → (a :* d) :* (e :* f) := (a :* e) :* (d :* f)) Z.≈-refl a d e f)
                   (solve #4 (λ c b e f → (c :* b) :* (e :* f) := (c :* e) :* (b :* f)) Z.≈-refl c b e f)
                   (Z.*-monoʳ-<-pos (Z.pos*pos (0<⇒num>0 0<r) (den>0 r)) h))

*-monoˡ-<-pos : ∀ {r} → 0ℚ < r → ∀ {p q} → p < q → r * p < r * q
*-monoˡ-<-pos {r} 0<r {p} {q} p<q = <-resp-≈ (*-comm p r) (*-comm q r) (*-monoʳ-<-pos 0<r p<q)

*-cancelʳ-<-pos : ∀ {r} → 0ℚ < r → ∀ {p q} → p * r < q * r → p < q
*-cancelʳ-<-pos {r} 0<r {p} {q} lt with compare p q
... | tri< p<q = p<q
... | tri≈ p≈q = ⊥-elim (<-irrefl (<-resp-≈ (*-cong p≈q (≈-refl {r})) ≈-refl lt))
... | tri> q<p = ⊥-elim (<-irrefl (<-trans lt (*-monoʳ-<-pos 0<r q<p)))

pos*pos : ∀ {p q} → 0ℚ < p → 0ℚ < q → 0ℚ < p * q
pos*pos {p} {q} 0<p 0<q = <-resp-≈ (*-zeroˡ q) ≈-refl (*-monoʳ-<-pos 0<q 0<p)

nonneg*nonneg : ∀ {p q} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
nonneg*nonneg {p} {q} 0≤p 0≤q = ≤-resp-≈ (*-zeroˡ q) ≈-refl (*-monoʳ-≤-nonneg 0≤q 0≤p)

0<1 : 0ℚ < 1ℚ
0<1 = num>0⇒0< {1ℚ} (Z.⁺suc-pos 0)

------------------------------------------------------------------------
-- Further properties of the order, proved only through the lemmas above
-- and the ℚ solver (the operations stay opaque from here on).

open ℚ-Solver using () renaming
  (solve to solveℚ; _:+_ to _⊕_; _:*_ to _⊛_; :-_ to ⊝_; _:=_ to _≐_; con to κ)

opaque
  unfolding _-_
  -‿def : ∀ p q → p - q ≈ p + (- q)
  -‿def p q = ≈-refl

-- p < q  ⇔  0 < q − p
<⇒0<- : ∀ {p q} → p < q → 0ℚ < q - p
<⇒0<- {p} {q} p<q =
  <-resp-≈ (+-inverseʳ p) (≈-sym (-‿def q p)) (+-monoˡ-< (- p) p<q)

0<-⇒< : ∀ {p q} → 0ℚ < q - p → p < q
0<-⇒< {p} {q} 0<q-p = <-resp-≈ (+-identityˡ p) eq (+-monoˡ-< p 0<q-p)
  where
    eq : (q - p) + p ≈ q
    eq = ≈-trans (+-cong (-‿def q p) (≈-refl {p}))
                 (solveℚ #2 (λ q p → (q ⊕ (⊝ p)) ⊕ p ≐ q) ≈-refl q p)

-- Adding a positive number increases.
<+pos : ∀ {ε} → 0ℚ < ε → ∀ p → p < p + ε
<+pos {ε} 0<ε p = <-resp-≈ (+-identityʳ p) ≈-refl (+-monoʳ-< p 0<ε)

-0≈0 : - 0ℚ ≈ 0ℚ
-0≈0 = solveℚ #1 (λ _ → ⊝ κ 0ℤ ≐ κ 0ℤ) ≈-refl 0ℚ

-pos< : ∀ {ε} → 0ℚ < ε → ∀ p → p - ε < p
-pos< {ε} 0<ε p = <-resp-≈ (≈-sym (-‿def p ε)) (+-identityʳ p)
                    (+-monoʳ-< p (<-resp-≈ ≈-refl -0≈0 (neg-anti-< 0<ε)))

-- One half.
½ : ℚ
½ = 1ℤ /suc 1

opaque
  unfolding _+_ _*_

  ½+½ : ½ + ½ ≈ 1ℚ
  ½+½ = ≈ᵠ (solve #1 (λ _ → (Z1 :* T :+ Z1 :* T) :* Z1 := Z1 :* (T :* T)) Z.≈-refl 0ℤ)
    where
      T : ∀ {n} → Z.ℤ-Solver.Polynomial n
      T = Z.ℤ-Solver.con (⁺ suc 1)

0<½ : 0ℚ < ½
0<½ = num>0⇒0< {½} (Z.⁺suc-pos 0)

-- Halving.
half : ℚ → ℚ
half p = p * ½

half+half : ∀ p → half p + half p ≈ p
half+half p = begin
  p * ½ + p * ½      ≈⟨ ≈-sym (*-distribˡ-+ p ½ ½) ⟩
  p * (½ + ½)        ≈⟨ *-cong (≈-refl {p}) ½+½ ⟩
  p * 1ℚ             ≈⟨ *-identityʳ p ⟩
  p                  ∎
  where open ≈-Reasoning

half-double : ∀ p → half (p + p) ≈ p
half-double p = ≈-trans (*-distribʳ-+ ½ p p) (half+half p)

half-pos : ∀ {p} → 0ℚ < p → 0ℚ < half p
half-pos 0<p = pos*pos 0<p 0<½

half-mono-< : ∀ {p q} → p < q → half p < half q
half-mono-< = *-monoʳ-<-pos 0<½

-- Density: between two distinct rationals there is another one.
mid : ℚ → ℚ → ℚ
mid p q = half (p + q)

density : ∀ {p q} → p < q → p < mid p q × mid p q < q
density {p} {q} p<q =
  <-resp-≈ (half-double p) ≈-refl (half-mono-< (+-monoʳ-< p p<q)) ,
  <-resp-≈ ≈-refl (half-double q) (half-mono-< (+-monoˡ-< q p<q))

-- A rational below and a rational above any given one.
below : ∀ p → p - 1ℚ < p
below p = -pos< 0<1 p

above : ∀ p → p < p + 1ℚ
above p = <+pos 0<1 p

-- Positive rationals have positive inverses.
pos⇒≉0 : ∀ {p} → 0ℚ < p → ¬ (p ≈ 0ℚ)
pos⇒≉0 0<p p≈0 = <-irrefl (<-resp-≈ ≈-refl p≈0 0<p)

-- If p > 0 and p·q = 1 then q > 0.  (Stated for an arbitrary q, so that
-- the case analysis is on a variable rather than on the expression p⁻¹.)
pos-inverse : ∀ {p q} → 0ℚ < p → p * q ≈ 1ℚ → 0ℚ < q
pos-inverse {p} {q} 0<p pq≈1 with compare q 0ℚ
... | tri> 0<q = 0<q
... | tri≈ q≈0 = ⊥-elim (0≉1 (≈-trans (≈-sym (*-zeroʳ p))
                         (≈-trans (*-cong (≈-refl {p}) (≈-sym q≈0)) pq≈1)))
... | tri< q<0 = ⊥-elim (<-irrefl (<-trans (<-resp-≈ pq≈1 ≈-refl neg) 0<1))
  where
    neg : p * q < 0ℚ
    neg = <-resp-≈ (*-comm q p) (*-zeroˡ p) (*-monoʳ-<-pos 0<p q<0)

⁻¹-pos : ∀ {p} (0<p : 0ℚ < p) → 0ℚ < _⁻¹ p {pos⇒≉0 0<p}
⁻¹-pos {p} 0<p = pos-inverse 0<p (*-inverseʳ p {pos⇒≉0 0<p})

------------------------------------------------------------------------
-- The Archimedean property.

private
  ⁺≤⁺*pos : ∀ m {b} → Pos b → ⁺ m ≤ℤ ⁺ m *ℤ b
  ⁺≤⁺*pos m {b} 0<b with Z.pos⇒∃ 0<b
  ... | k , b≈ = Z.≤-resp-≈ Z.≈-refl
                   (Z.≈-trans (Z.⁺-* m (suc k)) (Z.*-cong (Z.≈-refl {⁺ m}) (Z.≈-sym b≈)))
                   (Z.⁺-mono-≤ (≡.subst (m N.≤_) (≡.sym (N.*-suc m k)) (N.m≤m+n m (m N.* k))))

  ⁺<⁺suc : ∀ m → ⁺ m <ℤ ⁺ suc m
  ⁺<⁺suc m = Z.∃⇒< 0 (Z.≈-trans (Z.≈-reflexive (≡.cong ⁺_ suc-m)) (Z.⁺-+ m 1))
    where
      suc-m : suc m ≡ m N.+ 1
      suc-m = ≡.sym (≡.trans (N.+-suc m 0) (≡.cong suc (N.+-identityʳ m)))

-- Every rational is smaller than some natural number.
archimedean : ∀ q → ∃[ n ] (q < ↑ (⁺ n))
archimedean q@(frac a b _) = suc Z.∣ a ∣ , <ᵠ (Z.≤-<-trans
  (Z.≤-trans (Z.≤-reflexive (Z.*-identityʳ a)) (Z.x≤⁺∣x∣ a))
  (Z.<-≤-trans (⁺<⁺suc Z.∣ a ∣) (⁺≤⁺*pos (suc Z.∣ a ∣) (den>0 q))))

-- The Archimedean property: for ε > 0, every rational is below some n·ε.
-- (Proved for any e with e·ε = 1, so that no case analysis happens on
-- an expression containing ε⁻¹.)
private
  archimedean-scaled : ∀ {ε e} → 0ℚ < ε → e * ε ≈ 1ℚ → ∀ q → ∃[ n ] (q < ↑ (⁺ n) * ε)
  -- (Projections rather than `with`: abstracting `archimedean (q * e)`
  -- out of the goal is extremely expensive for the type checker.)
  archimedean-scaled {ε} {e} 0<ε eε≈1 q = n , <-resp-≈ eq ≈-refl (*-monoʳ-<-pos 0<ε lt)
    where
      n : ℕ
      n = proj₁ (archimedean (q * e))
      lt : q * e < ↑ (⁺ n)
      lt = proj₂ (archimedean (q * e))
      eq : (q * e) * ε ≈ q
      eq = begin
        (q * e) * ε   ≈⟨ *-assoc q e ε ⟩
        q * (e * ε)   ≈⟨ *-cong (≈-refl {q}) eε≈1 ⟩
        q * 1ℚ        ≈⟨ *-identityʳ q ⟩
        q             ∎
        where open ≈-Reasoning

archimedean-ε : ∀ {ε} → 0ℚ < ε → ∀ q → ∃[ n ] (q < ↑ (⁺ n) * ε)
archimedean-ε {ε} 0<ε = archimedean-scaled 0<ε (*-inverseˡ ε {pos⇒≉0 0<ε})

------------------------------------------------------------------------
-- The countability of ℚ: list the fractions i/(j + 1), where (i , j)
-- runs through ℕ × ℕ and i through an enumeration of ℤ.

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

------------------------------------------------------------------------
-- 4.4 ℚ as an ordered field
--
-- An ordered field: a field with a total order compatible with the
-- operations.  The structure is stated for any set with an equivalence
-- relation, so that it can be reused for ℝ (Chapter 5) and to show that
-- ℂ admits no such order (Chapter 6).

module OrderedFields where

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

  -- Consequences valid in every ordered field: squares are non-negative,
  -- 0 < 1, and −1 is not non-negative.  (Chapter 6 uses the last one to
  -- show that ℂ is not an ordered field.)
  module OrderedFieldProperties {a : Level} {A : Set a} {_≈′_ _≤′_ : A → A → Set}
                                {_+′_ _*′_ : A → A → A} { -′_ : A → A } {0# 1# : A}
                                (F : IsOrderedField _≈′_ _≤′_ _+′_ _*′_ -′_ 0# 1#) where
    open IsOrderedField F
    open IsEquivalence isEquivalence using (refl~; sym~; trans~)
    open import Algebra.Bundles using (CommutativeRing)

    -- The field axioms make A a commutative ring of the standard library,
    -- whose general lemmas we reuse.
    commutativeRing : CommutativeRing a 0ℓ
    commutativeRing = record
      { Carrier = A ; _≈_ = _≈′_ ; _+_ = _+′_ ; _*_ = _*′_ ; -_ = -′_ ; 0# = 0# ; 1# = 1#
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
              ; inverse = +-inverseˡᶠ , λ x → trans~ (+-commᶠ x (-′ x)) (+-inverseˡᶠ x)
              ; ⁻¹-cong = -‿congᶠ }
            ; comm = +-commᶠ }
          ; *-cong = *-congᶠ
          ; *-assoc = *-assocᶠ
          ; *-identity = *-identityˡᶠ , λ x → trans~ (*-commᶠ x 1#) (*-identityˡᶠ x)
          ; distrib = distribˡᶠ , λ x y z → trans~ (*-commᶠ (y +′ z) x)
                                            (trans~ (distribˡᶠ x y z) (+-congᶠ (*-commᶠ x y) (*-commᶠ x z))) }
        ; *-comm = *-commᶠ } }

    open CommutativeRing commutativeRing using (ring)
    open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive)

    -- x ≤ 0 ⇒ 0 ≤ −x
    nonpos⇒neg-nonneg : ∀ {x} → x ≤′ 0# → 0# ≤′ (-′ x)
    nonpos⇒neg-nonneg {x} x≤0 =
      ≤-resp-≈ᶠ (trans~ (+-commᶠ x (-′ x)) (+-inverseˡᶠ x)) (+-identityˡᶠ (-′ x)) (+-mono-≤ᶠ (-′ x) x≤0)

    -- Squares are non-negative.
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

    0≤1 : 0# ≤′ 1#
    0≤1 = ≤-resp-≈ᶠ refl~ (*-identityˡᶠ 1#) (0≤x*x 1#)

    -- −1 is not non-negative: otherwise 1 ≤ 0 ≤ 1, so 0 = 1.
    ¬0≤-1 : ¬ (0# ≤′ (-′ 1#))
    ¬0≤-1 0≤-1 = 0≉1ᶠ (≤-antisymᶠ 0≤1 1≤0)
      where
        1≤0 : 1# ≤′ 0#
        1≤0 = ≤-resp-≈ᶠ (+-identityˡᶠ 1#) (+-inverseˡᶠ 1#) (+-mono-≤ᶠ 1# 0≤-1)

open OrderedFields public using (IsOrderedField; module OrderedFieldProperties)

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
