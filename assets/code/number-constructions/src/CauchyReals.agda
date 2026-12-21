------------------------------------------------------------------------
-- The real numbers as Cauchy sequences, constructively
--
-- An alternative to the Dedekind cuts of Chapter 5, following Bishop
-- (Foundations of Constructive Analysis; Bishop and Bridges, Chapter 2).
-- A real number is a *regular* sequence of rationals:
--
--     x : ℕ → ℚ   with   ∣ x m − x n ∣ ≤ 1/(m+1) + 1/(n+1)  for all m, n.
--
-- So x n is a rational approximation of the real number x with error at
-- most 1/(n+1), and the rate of convergence is part of the definition:
-- no "there exists an N" has to be searched for.  Two regular sequences
-- are equal when  ∣ x n − y n ∣ ≤ 2/(n+1)  for all n.
--
-- Unlike Chapter 5, everything here is constructive: the module is
-- checked with --safe and uses no postulate (in particular, no excluded
-- middle).  The price is that the order is not total: we cannot decide,
-- for arbitrary reals, whether x ≤ y or y ≤ x.  What remains is the
-- "approximate splitting" principle  x < y → x < z ⊎ z < y.
--
-- The file has three parts.
--
-- Part I (below):
--   1. A rational toolkit: absolute value, two-sided bounds, 1/(n+1)
--   2. Regular sequences and their equality
--   3. The embedding of ℚ
--   4. Addition and negation
--   5. Positivity, order, and approximate splitting
-- Part II: multiplication; ℝ is a commutative ring; inverses of reals
--   apart from 0 (ℝ is a Heyting field)
-- Part III: completeness (every Cauchy sequence with a modulus
--   converges), density of ℚ, the Archimedean property
--
-- The comparison with the Dedekind cuts of Chapter 5 is in
-- CauchyDedekind.agda (it is not --safe, since Chapter 5 is classical).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module CauchyReals where

open import Level using (0ℓ)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum as Sum
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl)
import Relation.Binary.Bundles as B
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Ch1Preliminaries using (Setoid; IsEquivalence)
import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
import Ch3Integers as Z
open Z using (ℤ; ⁺_; 0ℤ; 1ℤ)
import Ch4Rationals as Q
open Q using (ℚ; 0ℚ; 1ℚ; ↑_; _/suc_)
  renaming (_≈_ to _≈q_; _≤_ to _≤q_; _<_ to _<q_;
            _+_ to _+q_; _*_ to _*q_; -_ to -q_; _-_ to _-q_)
open Q.ℚ-Solver using () renaming
  (solve to solveℚ; _:+_ to _⊕_; _:*_ to _⊛_; :-_ to ⊝_; _:=_ to _≐_; con to κ)

private
  module QR = Q.≈-Reasoning

------------------------------------------------------------------------
-- 1. A rational toolkit
------------------------------------------------------------------------

-- Subtraction, written with the solver's operations.
private
  sub : ∀ p q → p -q q ≈q p +q (-q q)
  sub = Q.-‿def

  0≤-neg : ∀ {q} → q ≤q 0ℚ → 0ℚ ≤q -q q
  0≤-neg q≤0 = Q.≤-resp-≈ Q.-0≈0 Q.≈-refl (Q.neg-anti-≤ q≤0)

  neg≤0 : ∀ {q} → 0ℚ ≤q q → -q q ≤q 0ℚ
  neg≤0 0≤q = Q.≤-resp-≈ Q.≈-refl Q.-0≈0 (Q.neg-anti-≤ 0≤q)

  neg-neg : ∀ q → -q (-q q) ≈q q
  neg-neg q = solveℚ #1 (λ q → ⊝ (⊝ q) ≐ q) Q.≈-refl q

------------------------------------------------------------------------
-- 1.1 Absolute value
--
-- ∣ q ∣ is q or −q, according to the sign of q.  It is characterised by
-- three facts (q ≤ ∣ q ∣, −q ≤ ∣ q ∣, and ∣ q ∣ is the least such bound);
-- everything else is proved from them.

opaque
  private
    abs : (q : ℚ) → Dec (0ℚ ≤q q) → ℚ
    abs q (yes _) = q
    abs q (no _)  = -q q

    abs-≥ : ∀ q d → q ≤q abs q d
    abs-≥ q (yes _)   = Q.≤-refl
    abs-≥ q (no ¬0≤q) = Q.≤-trans (Q.<⇒≤ (Q.≰⇒> ¬0≤q)) (0≤-neg (Q.<⇒≤ (Q.≰⇒> ¬0≤q)))

    abs-≥- : ∀ q d → -q q ≤q abs q d
    abs-≥- q (yes 0≤q) = Q.≤-trans (neg≤0 0≤q) 0≤q
    abs-≥- q (no _)    = Q.≤-refl

    abs-lub : ∀ q d {e} → q ≤q e → -q q ≤q e → abs q d ≤q e
    abs-lub q (yes _) q≤e _  = q≤e
    abs-lub q (no _)  _ -q≤e = -q≤e

  ∣_∣ : ℚ → ℚ
  ∣ q ∣ = abs q (0ℚ Q.≤? q)

  ∣∣-≥ : ∀ q → q ≤q ∣ q ∣
  ∣∣-≥ q = abs-≥ q (0ℚ Q.≤? q)

  ∣∣-≥- : ∀ q → -q q ≤q ∣ q ∣
  ∣∣-≥- q = abs-≥- q (0ℚ Q.≤? q)

  ∣∣-lub : ∀ {q e} → q ≤q e → -q q ≤q e → ∣ q ∣ ≤q e
  ∣∣-lub {q} = abs-lub q (0ℚ Q.≤? q)

∣∣-nonneg : ∀ q → 0ℚ ≤q ∣ q ∣
∣∣-nonneg q = helper (Q.≤-total 0ℚ q)
  where
    helper : 0ℚ ≤q q ⊎ q ≤q 0ℚ → 0ℚ ≤q ∣ q ∣
    helper (inj₁ 0≤q) = Q.≤-trans 0≤q (∣∣-≥ q)
    helper (inj₂ q≤0) = Q.≤-trans (0≤-neg q≤0) (∣∣-≥- q)

∣∣-mono : ∀ {p q} → p ≈q q → ∣ p ∣ ≤q ∣ q ∣
∣∣-mono {p} {q} p≈q =
  ∣∣-lub (Q.≤-resp-≈ (Q.≈-sym p≈q) Q.≈-refl (∣∣-≥ q))
         (Q.≤-resp-≈ (Q.-‿cong (Q.≈-sym p≈q)) Q.≈-refl (∣∣-≥- q))

∣∣-cong : ∀ {p q} → p ≈q q → ∣ p ∣ ≈q ∣ q ∣
∣∣-cong p≈q = Q.≤-antisym (∣∣-mono p≈q) (∣∣-mono (Q.≈-sym p≈q))

-- ∣ −q ∣ = ∣ q ∣
∣-∣ : ∀ q → ∣ -q q ∣ ≈q ∣ q ∣
∣-∣ q = Q.≤-antisym
  (∣∣-lub (∣∣-≥- q) (Q.≤-resp-≈ (Q.≈-sym (neg-neg q)) Q.≈-refl (∣∣-≥ q)))
  (∣∣-lub (Q.≤-resp-≈ (neg-neg q) Q.≈-refl (∣∣-≥- (-q q))) (∣∣-≥ (-q q)))

-- The triangle inequality.
∣∣-triangle : ∀ p q → ∣ p +q q ∣ ≤q ∣ p ∣ +q ∣ q ∣
∣∣-triangle p q = ∣∣-lub (Q.+-mono-≤ (∣∣-≥ p) (∣∣-≥ q))
  (Q.≤-resp-≈ (solveℚ #2 (λ p q → (⊝ p) ⊕ (⊝ q) ≐ ⊝ (p ⊕ q)) Q.≈-refl p q) Q.≈-refl
              (Q.+-mono-≤ (∣∣-≥- p) (∣∣-≥- q)))

------------------------------------------------------------------------
-- 1.2 Two-sided bounds
--
-- p ∼[ e ] q  says that p and q are at distance at most e.  It is
-- equivalent to ∣ p − q ∣ ≤ e (see ∣-∣≤⇒∼ and ∼⇒∣-∣≤ below), but it is
-- stated with additions only, which makes it easy to compute with.

infix 4 _∼[_]_

record _∼[_]_ (p e q : ℚ) : Set where
  constructor close
  field
    upper : p ≤q q +q e
    lower : q ≤q p +q e
open _∼[_]_ public

∣-∣≤⇒∼ : ∀ {p q e} → ∣ p -q q ∣ ≤q e → p ∼[ e ] q
∣-∣≤⇒∼ {p} {q} {e} h = close
  (Q.≤-resp-≈ eq₁ (Q.+-comm e q) (Q.+-monoˡ-≤ q (Q.≤-trans (∣∣-≥ (p -q q)) h)))
  (Q.≤-resp-≈ eq₂ (Q.+-comm e p) (Q.+-monoˡ-≤ p (Q.≤-trans (∣∣-≥- (p -q q)) h)))
  where
    eq₁ : (p -q q) +q q ≈q p
    eq₁ = Q.≈-trans (Q.+-cong (sub p q) (Q.≈-refl {q}))
                    (solveℚ #2 (λ p q → (p ⊕ ⊝ q) ⊕ q ≐ p) Q.≈-refl p q)
    eq₂ : (-q (p -q q)) +q p ≈q q
    eq₂ = Q.≈-trans (Q.+-cong (Q.-‿cong (sub p q)) (Q.≈-refl {p}))
                    (solveℚ #2 (λ p q → (⊝ (p ⊕ ⊝ q)) ⊕ p ≐ q) Q.≈-refl p q)

∼⇒∣-∣≤ : ∀ {p q e} → p ∼[ e ] q → ∣ p -q q ∣ ≤q e
∼⇒∣-∣≤ {p} {q} {e} (close u l) = ∣∣-lub
  (Q.≤-resp-≈ (Q.≈-sym (sub p q)) eq₁ (Q.+-monoˡ-≤ (-q q) u))
  (Q.≤-resp-≈ eq₂ eq₃ (Q.+-monoˡ-≤ (-q p) l))
  where
    eq₁ : (q +q e) +q (-q q) ≈q e
    eq₁ = solveℚ #2 (λ q e → (q ⊕ e) ⊕ ⊝ q ≐ e) Q.≈-refl q e
    eq₂ : q +q (-q p) ≈q -q (p -q q)
    eq₂ = Q.≈-trans (solveℚ #2 (λ p q → q ⊕ ⊝ p ≐ ⊝ (p ⊕ ⊝ q)) Q.≈-refl p q)
                    (Q.-‿cong (Q.≈-sym (sub p q)))
    eq₃ : (p +q e) +q (-q p) ≈q e
    eq₃ = solveℚ #2 (λ p e → (p ⊕ e) ⊕ ⊝ p ≐ e) Q.≈-refl p e

∼-≈ : ∀ {p q e} → p ≈q q → 0ℚ ≤q e → p ∼[ e ] q
∼-≈ {p} {q} {e} p≈q 0≤e = close
  (Q.≤-resp-≈ (Q.≈-sym p≈q) Q.≈-refl (≤+ q))
  (Q.≤-resp-≈ p≈q Q.≈-refl (≤+ p))
  where
    ≤+ : ∀ r → r ≤q r +q e
    ≤+ r = Q.≤-resp-≈ (Q.+-identityʳ r) Q.≈-refl (Q.+-monoʳ-≤ r 0≤e)

∼-refl : ∀ {p e} → 0ℚ ≤q e → p ∼[ e ] p
∼-refl = ∼-≈ Q.≈-refl

∼-sym : ∀ {p q e} → p ∼[ e ] q → q ∼[ e ] p
∼-sym (close u l) = close l u

∼-trans : ∀ {p q r e f} → p ∼[ e ] q → q ∼[ f ] r → p ∼[ e +q f ] r
∼-trans {p} {q} {r} {e} {f} (close u₁ l₁) (close u₂ l₂) = close
  (Q.≤-trans u₁ (Q.≤-resp-≈ Q.≈-refl (solveℚ #3 (λ r e f → (r ⊕ f) ⊕ e ≐ r ⊕ (e ⊕ f)) Q.≈-refl r e f)
                                     (Q.+-monoˡ-≤ e u₂)))
  (Q.≤-trans l₂ (Q.≤-resp-≈ Q.≈-refl (solveℚ #3 (λ p e f → (p ⊕ e) ⊕ f ≐ p ⊕ (e ⊕ f)) Q.≈-refl p e f)
                                     (Q.+-monoˡ-≤ f l₁)))

∼-weaken : ∀ {p q e f} → e ≤q f → p ∼[ e ] q → p ∼[ f ] q
∼-weaken {p} {q} e≤f (close u l) =
  close (Q.≤-trans u (Q.+-monoʳ-≤ q e≤f)) (Q.≤-trans l (Q.+-monoʳ-≤ p e≤f))

∼-cong : ∀ {p p′ q q′ e e′} → p ≈q p′ → e ≈q e′ → q ≈q q′ → p ∼[ e ] q → p′ ∼[ e′ ] q′
∼-cong p≈ e≈ q≈ (close u l) =
  close (Q.≤-resp-≈ p≈ (Q.+-cong q≈ e≈) u) (Q.≤-resp-≈ q≈ (Q.+-cong p≈ e≈) l)

∼-+ : ∀ {p q p′ q′ e f} → p ∼[ e ] q → p′ ∼[ f ] q′ → p +q p′ ∼[ e +q f ] q +q q′
∼-+ {p} {q} {p′} {q′} {e} {f} (close u₁ l₁) (close u₂ l₂) = close
  (Q.≤-resp-≈ Q.≈-refl (solveℚ #4 (λ q q′ e f → (q ⊕ e) ⊕ (q′ ⊕ f) ≐ (q ⊕ q′) ⊕ (e ⊕ f)) Q.≈-refl q q′ e f)
              (Q.+-mono-≤ u₁ u₂))
  (Q.≤-resp-≈ Q.≈-refl (solveℚ #4 (λ p p′ e f → (p ⊕ e) ⊕ (p′ ⊕ f) ≐ (p ⊕ p′) ⊕ (e ⊕ f)) Q.≈-refl p p′ e f)
              (Q.+-mono-≤ l₁ l₂))

∼-neg : ∀ {p q e} → p ∼[ e ] q → -q p ∼[ e ] -q q
∼-neg {p} {q} {e} (close u l) = close (flip l) (flip u)
  where
    -- from  b ≤ a + e  to  −a ≤ −b + e
    flip : ∀ {a b} → b ≤q a +q e → -q a ≤q -q b +q e
    flip {a} {b} h = Q.≤-resp-≈ (solveℚ #2 (λ a e → ⊝ (a ⊕ e) ⊕ e ≐ ⊝ a) Q.≈-refl a e) Q.≈-refl
                                (Q.+-monoˡ-≤ e (Q.neg-anti-≤ h))

-- Reading off one-sided bounds.
∼-lower : ∀ {p q e} → p ∼[ e ] q → p -q e ≤q q
∼-lower {p} {q} {e} (close u _) =
  Q.≤-resp-≈ (Q.≈-sym (sub p e)) (solveℚ #2 (λ q e → (q ⊕ e) ⊕ ⊝ e ≐ q) Q.≈-refl q e) (Q.+-monoˡ-≤ (-q e) u)

------------------------------------------------------------------------
-- 1.3 The rationals 1/(n+1)

infix 8 1/suc_

1/suc_ : ℕ → ℚ
1/suc n = 1ℤ /suc n

1/suc-pos : ∀ n → 0ℚ <q 1/suc n
1/suc-pos n = Q.num>0⇒0< {1/suc n} (Z.⁺suc-pos 0)

1/suc-nonneg : ∀ n → 0ℚ ≤q 1/suc n
1/suc-nonneg n = Q.<⇒≤ (1/suc-pos n)

-- 1/(n+1) decreases with n.
1/suc-anti : ∀ {m n} → m N.≤ n → 1/suc n ≤q 1/suc m
1/suc-anti {m} {n} m≤n = Q.≤ᵠ (Z.≤-resp-≈ (Z.≈-sym (Z.*-identityˡ (⁺ suc m))) (Z.≈-sym (Z.*-identityˡ (⁺ suc n)))
                                          (Z.⁺-mono-≤ (N.s≤s m≤n)))

↑⁺-mono : ∀ {m n} → m N.≤ n → ↑ (⁺ m) ≤q ↑ (⁺ n)
↑⁺-mono {m} {n} m≤n = Q.≤ᵠ (Z.≤-resp-≈ (Z.≈-sym (Z.*-identityʳ (⁺ m))) (Z.≈-sym (Z.*-identityʳ (⁺ n)))
                                      (Z.⁺-mono-≤ m≤n))

-- (n + 1) · 1/(n+1) = 1.  This is the only fact about 1/(n+1) that needs
-- to look inside the (opaque) multiplication of Chapter 4: it is an
-- identity between two concrete fractions.
opaque
  unfolding Q._*_

  ↑suc*1/suc : ∀ n → ↑ (⁺ suc n) *q 1/suc n ≈q 1ℚ
  ↑suc*1/suc n = Q.≈ᵠ (Z.ℤ-Solver.solve #1 (λ a → (a :* Z1) :* Z1 := Z1 :* (Z1 :* a)) Z.≈-refl (⁺ suc n))
    where
      open Z.ℤ-Solver using (_:*_; _:=_)
      Z1 : ∀ {k} → Z.ℤ-Solver.Polynomial k
      Z1 = Z.ℤ-Solver.con 1ℤ

-- The index 2n + 1, at which sums are sampled:  1/(2n+2) + 1/(2n+2) = 1/(n+1).
odd : ℕ → ℕ
odd n = n N.+ suc n

1/suc-odd : ∀ n → 1/suc (odd n) +q 1/suc (odd n) ≈q 1/suc n
1/suc-odd n = begin
  e +q e                         ≈⟨ Q.≈-sym (Q.*-identityʳ (e +q e)) ⟩
  (e +q e) *q 1ℚ                 ≈⟨ Q.*-cong (Q.≈-refl {e +q e}) (Q.≈-sym (↑suc*1/suc n)) ⟩
  (e +q e) *q (a *q f)           ≈⟨ solveℚ #3 (λ a e f → (e ⊕ e) ⊛ (a ⊛ f) ≐ ((a ⊕ a) ⊛ e) ⊛ f) Q.≈-refl a e f ⟩
  ((a +q a) *q e) *q f           ≈⟨ Q.*-cong (Q.*-cong (Q.≈-sym (Q.↑-+ (⁺ suc n) (⁺ suc n))) (Q.≈-refl {e})) (Q.≈-refl {f}) ⟩
  (↑ (⁺ suc (odd n)) *q e) *q f  ≈⟨ Q.*-cong (↑suc*1/suc (odd n)) (Q.≈-refl {f}) ⟩
  1ℚ *q f                        ≈⟨ Q.*-identityˡ f ⟩
  f                              ∎
  where
    open QR
    a e f : ℚ
    a = ↑ (⁺ suc n)
    e = 1/suc (odd n)
    f = 1/suc n

odd-≥ : ∀ n → n N.≤ odd n
odd-≥ n = N.m≤m+n n (suc n)

-- The Archimedean property, in the form used for regular sequences:
-- (k+1)/(m+1) is eventually below any positive rational.
1/suc-small : ∀ k {δ} → 0ℚ <q δ → ∃[ m ] (↑ (⁺ suc k) *q 1/suc m <q δ)
1/suc-small k {δ} 0<δ = n , Q.<-resp-≈ Q.≈-refl eq (Q.*-monoʳ-<-pos (1/suc-pos n) lt)
  where
    n : ℕ
    n = proj₁ (Q.archimedean-ε 0<δ (↑ (⁺ suc k)))
    lt₀ : ↑ (⁺ suc k) <q ↑ (⁺ n) *q δ
    lt₀ = proj₂ (Q.archimedean-ε 0<δ (↑ (⁺ suc k)))
    lt : ↑ (⁺ suc k) <q ↑ (⁺ suc n) *q δ
    lt = Q.<-≤-trans lt₀ (Q.*-monoʳ-≤-nonneg (Q.<⇒≤ 0<δ) (↑⁺-mono (N.n≤1+n n)))
    eq : (↑ (⁺ suc n) *q δ) *q 1/suc n ≈q δ
    eq = Q.≈-trans (solveℚ #3 (λ a d e → (a ⊛ d) ⊛ e ≐ d ⊛ (a ⊛ e)) Q.≈-refl (↑ (⁺ suc n)) δ (1/suc n))
         (Q.≈-trans (Q.*-cong (Q.≈-refl {δ}) (↑suc*1/suc n)) (Q.*-identityʳ δ))

1/suc-< : ∀ {δ} → 0ℚ <q δ → ∃[ m ] (1/suc m <q δ)
1/suc-< {δ} 0<δ = proj₁ (1/suc-small 0 0<δ) ,
  Q.<-resp-≈ (solveℚ #1 (λ e → κ (⁺ 1) ⊛ e ≐ e) Q.≈-refl (1/suc (proj₁ (1/suc-small 0 0<δ)))) Q.≈-refl
             (proj₂ (1/suc-small 0 0<δ))

-- If a ≤ b + (k+1)/(j+1) for every j, then a ≤ b.
≤-by-1/suc : ∀ k {a b} → (∀ j → a ≤q b +q ↑ (⁺ suc k) *q 1/suc j) → a ≤q b
≤-by-1/suc k {a} {b} h = Q.≮⇒≥ absurd
  where
    absurd : ¬ (b <q a)
    absurd b<a = Q.<-irrefl (Q.≤-<-trans (h m) (Q.<-resp-≈ Q.≈-refl eq (Q.+-monoʳ-< b small)))
      where
        0<δ : 0ℚ <q a -q b
        0<δ = Q.<⇒0<- b<a
        m : ℕ
        m = proj₁ (1/suc-small k 0<δ)
        small : ↑ (⁺ suc k) *q 1/suc m <q a -q b
        small = proj₂ (1/suc-small k 0<δ)
        eq : b +q (a -q b) ≈q a
        eq = Q.≈-trans (Q.+-cong (Q.≈-refl {b}) (sub a b)) (solveℚ #2 (λ a b → b ⊕ (a ⊕ ⊝ b) ≐ a) Q.≈-refl a b)

-- The same, for two-sided bounds.
∼-by-1/suc : ∀ k {p q e} → (∀ j → p ∼[ e +q ↑ (⁺ suc k) *q 1/suc j ] q) → p ∼[ e ] q
∼-by-1/suc k {p} {q} {e} h = close
  (≤-by-1/suc k (λ j → Q.≤-resp-≈ Q.≈-refl (assoc q j) (upper (h j))))
  (≤-by-1/suc k (λ j → Q.≤-resp-≈ Q.≈-refl (assoc p j) (lower (h j))))
  where
    assoc : ∀ r j → r +q (e +q ↑ (⁺ suc k) *q 1/suc j) ≈q (r +q e) +q ↑ (⁺ suc k) *q 1/suc j
    assoc r j = Q.≈-sym (Q.+-assoc r e (↑ (⁺ suc k) *q 1/suc j))

------------------------------------------------------------------------
-- 1.4 Rearranging inequalities
--
-- To prove c ≤ d from a ≤ b, it suffices that c + b = d + a, an identity
-- that the ring solver can check.  (Caveat: the solver compares the
-- integer coefficients of its normal forms literally, as pairs of
-- naturals, so 4 − 1 and 3 differ there.  Inside a rearrangement every
-- variable should have coefficients of one sign, or cancelling ones.)
≤-rearrange : ∀ {a b c d} → a ≤q b → c +q b ≈q d +q a → c ≤q d
≤-rearrange {a} {b} {c} {d} a≤b eq =
  Q.≤-resp-≈ (cancel c b) (cancel d b)
    (Q.+-monoˡ-≤ (-q b) (Q.≤-resp-≈ (Q.≈-sym eq) Q.≈-refl (Q.+-monoʳ-≤ d a≤b)))
  where
    cancel : ∀ p q → (p +q q) +q (-q q) ≈q p
    cancel p q = solveℚ #2 (λ p q → (p ⊕ q) ⊕ ⊝ q ≐ p) Q.≈-refl p q

<-rearrange : ∀ {a b c d} → a <q b → c +q b ≈q d +q a → c <q d
<-rearrange {a} {b} {c} {d} a<b eq =
  Q.<-resp-≈ (cancel c b) (cancel d b)
    (Q.+-monoˡ-< (-q b) (Q.<-resp-≈ (Q.≈-sym eq) Q.≈-refl (Q.+-monoʳ-< d a<b)))
  where
    cancel : ∀ p q → (p +q q) +q (-q q) ≈q p
    cancel p q = solveℚ #2 (λ p q → (p ⊕ q) ⊕ ⊝ q ≐ p) Q.≈-refl p q

+-mono-<-≤ : ∀ {a b c d} → a <q b → c ≤q d → a +q c <q b +q d
+-mono-<-≤ {a} {b} {c} {d} a<b c≤d = Q.<-≤-trans (Q.+-monoˡ-< c a<b) (Q.+-monoʳ-≤ b c≤d)

-- p < q  ⇔  0 < q + (−p)
<⇒0<+- : ∀ {p q} → p <q q → 0ℚ <q q +q (-q p)
<⇒0<+- {p} {q} p<q = Q.<-resp-≈ Q.≈-refl (sub q p) (Q.<⇒0<- p<q)

-- −e ≤ q  ⇔  0 ≤ q + e
≥-‿⇒0≤+ : ∀ {q e} → -q e ≤q q → 0ℚ ≤q q +q e
≥-‿⇒0≤+ {q} {e} h = ≤-rearrange h (solveℚ #2 (λ q e → κ 0ℤ ⊕ q ≐ (q ⊕ e) ⊕ ⊝ e) Q.≈-refl q e)

0≤+⇒≥-‿ : ∀ {q e} → 0ℚ ≤q q +q e → -q e ≤q q
0≤+⇒≥-‿ {q} {e} h = ≤-rearrange h (solveℚ #2 (λ q e → ⊝ e ⊕ (q ⊕ e) ≐ q ⊕ κ 0ℤ) Q.≈-refl q e)

sum-nonneg : ∀ m n → 0ℚ ≤q 1/suc m +q 1/suc n
sum-nonneg m n = Q.≤-resp-≈ (Q.+-identityʳ 0ℚ) Q.≈-refl (Q.+-mono-≤ (1/suc-nonneg m) (1/suc-nonneg n))

2/suc-nonneg : ∀ n → 0ℚ ≤q 1/suc n +q 1/suc n
2/suc-nonneg n = sum-nonneg n n

------------------------------------------------------------------------
-- 2. Regular sequences
------------------------------------------------------------------------

-- A real number is a regular sequence of rationals: its n-th term
-- approximates it with an error of at most 1/(n+1).
record ℝ : Set where
  constructor mkℝ
  field
    seq : ℕ → ℚ
    reg : ∀ m n → ∣ seq m -q seq n ∣ ≤q 1/suc m +q 1/suc n
open ℝ public

-- Regularity, as a two-sided bound.
reg∼ : ∀ x m n → seq x m ∼[ 1/suc m +q 1/suc n ] seq x n
reg∼ x m n = ∣-∣≤⇒∼ (reg x m n)

-- Two reals are equal when their n-th terms are within 2/(n+1).
infix 4 _≃_

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≃-bound : ∀ n → ∣ seq x n -q seq y n ∣ ≤q 1/suc n +q 1/suc n
open _≃_ public

≃⇒∼ : ∀ {x y} → x ≃ y → ∀ n → seq x n ∼[ 1/suc n +q 1/suc n ] seq y n
≃⇒∼ x≃y n = ∣-∣≤⇒∼ (≃-bound x≃y n)

∼⇒≃ : ∀ {x y} → (∀ n → seq x n ∼[ 1/suc n +q 1/suc n ] seq y n) → x ≃ y
∼⇒≃ h = ≃ʳ (λ n → ∼⇒∣-∣≤ (h n))

-- Sequences that agree term by term are equal reals.
pointwise : ∀ {x y} → (∀ n → seq x n ≈q seq y n) → x ≃ y
pointwise h = ∼⇒≃ (λ n → ∼-≈ (h n) (2/suc-nonneg n))

-- To prove x ≃ y it suffices to bound ∣ x n − y n ∣ by
-- 2/(n+1) + (k+1)/(j+1), for every j.
≃-approx : ∀ k {x y} → (∀ n j → seq x n ∼[ (1/suc n +q 1/suc n) +q ↑ (⁺ suc k) *q 1/suc j ] seq y n) → x ≃ y
≃-approx k h = ∼⇒≃ (λ n → ∼-by-1/suc k (h n))

-- ≃ is an equivalence relation.  Reflexivity is regularity at m = n;
-- transitivity compares x n and z n through x m, y m and z m, for an
-- arbitrary m, and lets m grow.
≃-refl : ∀ {x} → x ≃ x
≃-refl {x} = ≃ʳ (λ n → reg x n n)

≃-sym : ∀ {x y} → x ≃ y → y ≃ x
≃-sym x≃y = ∼⇒≃ (λ n → ∼-sym (≃⇒∼ x≃y n))

≃-trans : ∀ {x y z} → x ≃ y → y ≃ z → x ≃ z
≃-trans {x} {y} {z} x≃y y≃z = ≃-approx 5 bound
  where
    bound : ∀ n m → seq x n ∼[ (1/suc n +q 1/suc n) +q ↑ (⁺ 6) *q 1/suc m ] seq z n
    bound n m = ∼-cong Q.≈-refl eq Q.≈-refl
      (∼-trans (∼-trans (reg∼ x n m) (≃⇒∼ x≃y m)) (∼-trans (≃⇒∼ y≃z m) (reg∼ z m n)))
      where
        a b : ℚ
        a = 1/suc n
        b = 1/suc m
        eq : ((a +q b) +q (b +q b)) +q ((b +q b) +q (b +q a)) ≈q (a +q a) +q ↑ (⁺ 6) *q b
        eq = solveℚ #2 (λ a b → ((a ⊕ b) ⊕ (b ⊕ b)) ⊕ ((b ⊕ b) ⊕ (b ⊕ a)) ≐ (a ⊕ a) ⊕ κ (⁺ 6) ⊛ b) Q.≈-refl a b

≃-isEquivalence : IsEquivalence _≃_
≃-isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }

ℝ-setoid : Setoid 0ℓ 0ℓ
ℝ-setoid = record { Carrier = ℝ ; _≈_ = _≃_ ; isEquivalence = ≃-isEquivalence }

ℝ-setoidᴮ : B.Setoid 0ℓ 0ℓ
ℝ-setoidᴮ = record
  { Carrier = ℝ ; _≈_ = _≃_
  ; isEquivalence = record { refl = ≃-refl ; sym = ≃-sym ; trans = ≃-trans } }

module ≃-Reasoning = SetoidReasoning ℝ-setoidᴮ

-- Bishop's Lemma 2.3: x ≃ y exactly when, for every j, the terms of x
-- and y are eventually within 1/(j+1).
≃⇒eventually : ∀ {x y} → x ≃ y → ∀ j → ∃[ N ] (∀ n → N N.≤ n → seq x n ∼[ 1/suc j ] seq y n)
≃⇒eventually x≃y j = odd j , λ n N≤n → ∼-weaken (le n N≤n) (≃⇒∼ x≃y n)
  where
    le : ∀ n → odd j N.≤ n → 1/suc n +q 1/suc n ≤q 1/suc j
    le n N≤n = Q.≤-resp-≈ Q.≈-refl (1/suc-odd j) (Q.+-mono-≤ (1/suc-anti N≤n) (1/suc-anti N≤n))

eventually⇒≃ : ∀ {x y} → (∀ j → ∃[ N ] (∀ n → N N.≤ n → seq x n ∼[ 1/suc j ] seq y n)) → x ≃ y
eventually⇒≃ {x} {y} h = ≃-approx 2 bound
  where
    bound : ∀ n j → seq x n ∼[ (1/suc n +q 1/suc n) +q ↑ (⁺ 3) *q 1/suc j ] seq y n
    bound n j = ∼-weaken le
      (∼-trans (∼-trans (reg∼ x n m) (proj₂ (h j) m N≤m)) (reg∼ y m n))
      where
        N m : ℕ
        N = proj₁ (h j)
        m = j N.+ N
        N≤m : N N.≤ m
        N≤m = ≡.subst (N N.≤_) (N.+-comm N j) (N.m≤m+n N j)
        a b c : ℚ
        a = 1/suc n
        b = 1/suc j
        c = 1/suc m
        c≤b : c ≤q b
        c≤b = 1/suc-anti (N.m≤m+n j N)
        le : ((a +q c) +q b) +q (c +q a) ≤q (a +q a) +q ↑ (⁺ 3) *q b
        le = Q.≤-resp-≈ Q.≈-refl
               (solveℚ #2 (λ a b → ((a ⊕ b) ⊕ b) ⊕ (b ⊕ a) ≐ (a ⊕ a) ⊕ κ (⁺ 3) ⊛ b) Q.≈-refl a b)
               (Q.+-mono-≤ (Q.+-monoˡ-≤ b (Q.+-monoʳ-≤ a c≤b)) (Q.+-monoˡ-≤ a c≤b))

------------------------------------------------------------------------
-- 3. The embedding of ℚ
------------------------------------------------------------------------

-- A rational is the constant sequence.
ι : ℚ → ℝ
seq (ι q) _   = q
reg (ι q) m n = ∼⇒∣-∣≤ (∼-refl (sum-nonneg m n))

0ℝ 1ℝ : ℝ
0ℝ = ι 0ℚ
1ℝ = ι 1ℚ

ι-cong : ∀ {p q} → p ≈q q → ι p ≃ ι q
ι-cong p≈q = pointwise (λ _ → p≈q)

-- ι is injective: if ∣ p − q ∣ ≤ 2/(n+1) for all n, then p = q.
ι-injective : ∀ {p q} → ι p ≃ ι q → p ≈q q
ι-injective {p} {q} h = Q.≤-antisym (≤-by-1/suc 1 (λ j → Q.≤-resp-≈ Q.≈-refl (eq q j) (upper (≃⇒∼ h j))))
                                    (≤-by-1/suc 1 (λ j → Q.≤-resp-≈ Q.≈-refl (eq p j) (lower (≃⇒∼ h j))))
  where
    eq : ∀ r j → r +q (1/suc j +q 1/suc j) ≈q r +q ↑ (⁺ 2) *q 1/suc j
    eq r j = solveℚ #2 (λ r e → r ⊕ (e ⊕ e) ≐ r ⊕ κ (⁺ 2) ⊛ e) Q.≈-refl r (1/suc j)

------------------------------------------------------------------------
-- 4. Addition and negation
------------------------------------------------------------------------

-- Bishop's sum: (x + y) n = x (2n+1) + y (2n+1).  Sampling at 2n + 1
-- halves the errors, so that the sum is again regular.
private
  +-reg : ∀ x y m n → seq x (odd m) +q seq y (odd m) ∼[ 1/suc m +q 1/suc n ] seq x (odd n) +q seq y (odd n)
  +-reg x y m n = ∼-cong Q.≈-refl eq Q.≈-refl (∼-+ (reg∼ x (odd m) (odd n)) (reg∼ y (odd m) (odd n)))
    where
      a b : ℚ
      a = 1/suc (odd m)
      b = 1/suc (odd n)
      eq : (a +q b) +q (a +q b) ≈q 1/suc m +q 1/suc n
      eq = Q.≈-trans (solveℚ #2 (λ a b → (a ⊕ b) ⊕ (a ⊕ b) ≐ (a ⊕ a) ⊕ (b ⊕ b)) Q.≈-refl a b)
                     (Q.+-cong (1/suc-odd m) (1/suc-odd n))

infixl 6 _+_ _-_
infix  8 -_

_+_ : ℝ → ℝ → ℝ
seq (x + y) n   = seq x (odd n) +q seq y (odd n)
reg (x + y) m n = ∼⇒∣-∣≤ (+-reg x y m n)

-_ : ℝ → ℝ
seq (- x) n   = -q seq x n
reg (- x) m n = ∼⇒∣-∣≤ (∼-neg (reg∼ x m n))

_-_ : ℝ → ℝ → ℝ
x - y = x + (- y)

-- Well-definedness.
+-cong : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x + y ≃ x′ + y′
+-cong x≃x′ y≃y′ = ∼⇒≃ λ n →
  ∼-cong Q.≈-refl (Q.+-cong (1/suc-odd n) (1/suc-odd n)) Q.≈-refl
         (∼-+ (≃⇒∼ x≃x′ (odd n)) (≃⇒∼ y≃y′ (odd n)))

-‿cong : ∀ {x y} → x ≃ y → - x ≃ - y
-‿cong x≃y = ∼⇒≃ (λ n → ∼-neg (≃⇒∼ x≃y n))

-- The laws of an abelian group.
+-comm : ∀ x y → x + y ≃ y + x
+-comm x y = pointwise (λ n → Q.+-comm (seq x (odd n)) (seq y (odd n)))

+-assoc : ∀ x y z → (x + y) + z ≃ x + (y + z)
+-assoc x y z = ∼⇒≃ λ n → ∼-weaken (le n)
  (∼-cong Q.≈-refl Q.≈-refl (Q.+-assoc (seq x (odd n)) (seq y (odd (odd n))) (seq z (odd (odd n))))
    (∼-+ (∼-+ (reg∼ x (odd (odd n)) (odd n)) (∼-refl {seq y (odd (odd n))} Q.≤-refl))
         (reg∼ z (odd n) (odd (odd n)))))
  where
    le : ∀ n → ((1/suc (odd (odd n)) +q 1/suc (odd n)) +q 0ℚ) +q (1/suc (odd n) +q 1/suc (odd (odd n)))
               ≤q 1/suc n +q 1/suc n
    le n = Q.≤-resp-≈ (Q.≈-sym eq) Q.≈-refl (Q.+-monoˡ-≤ (1/suc n) (1/suc-anti (odd-≥ n)))
      where
        c b : ℚ
        c = 1/suc (odd (odd n))
        b = 1/suc (odd n)
        eq : ((c +q b) +q 0ℚ) +q (b +q c) ≈q b +q 1/suc n
        eq = Q.≈-trans (solveℚ #2 (λ c b → ((c ⊕ b) ⊕ κ 0ℤ) ⊕ (b ⊕ c) ≐ (c ⊕ c) ⊕ (b ⊕ b)) Q.≈-refl c b)
                       (Q.+-cong (1/suc-odd (odd n)) (1/suc-odd n))

+-identityʳ : ∀ x → x + 0ℝ ≃ x
+-identityʳ x = ∼⇒≃ λ n → ∼-weaken (Q.+-monoˡ-≤ (1/suc n) (1/suc-anti (odd-≥ n)))
  (∼-cong (Q.≈-sym (Q.+-identityʳ (seq x (odd n)))) Q.≈-refl Q.≈-refl (reg∼ x (odd n) n))

+-identityˡ : ∀ x → 0ℝ + x ≃ x
+-identityˡ x = ≃-trans (+-comm 0ℝ x) (+-identityʳ x)

+-inverseʳ : ∀ x → x - x ≃ 0ℝ
+-inverseʳ x = pointwise (λ n → Q.+-inverseʳ (seq x (odd n)))

+-inverseˡ : ∀ x → (- x) + x ≃ 0ℝ
+-inverseˡ x = ≃-trans (+-comm (- x) x) (+-inverseʳ x)

-‿involutive : ∀ x → - (- x) ≃ x
-‿involutive x = pointwise (λ n → neg-neg (seq x n))

-‿+ : ∀ x y → - (x + y) ≃ (- x) + (- y)
-‿+ x y = pointwise (λ n → solveℚ #2 (λ a b → ⊝ (a ⊕ b) ≐ (⊝ a) ⊕ (⊝ b)) Q.≈-refl (seq x (odd n)) (seq y (odd n)))

-- The embedding preserves the operations (term by term, on the nose).
ι-+ : ∀ p q → ι (p +q q) ≃ ι p + ι q
ι-+ p q = pointwise (λ _ → Q.≈-refl)

ι-neg : ∀ q → ι (-q q) ≃ - ι q
ι-neg q = pointwise (λ _ → Q.≈-refl)

-- ℝ is an abelian group under addition (as a structure of the standard
-- library, so that its algebraic lemmas can be reused).
open import Algebra.Bundles using (AbelianGroup)

ℝ-+-abelianGroup : AbelianGroup 0ℓ 0ℓ
ℝ-+-abelianGroup = record
  { Carrier = ℝ ; _≈_ = _≃_ ; _∙_ = _+_ ; ε = 0ℝ ; _⁻¹ = -_
  ; isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = ≃-refl ; sym = ≃-sym ; trans = ≃-trans }
            ; ∙-cong = +-cong }
          ; assoc = +-assoc }
        ; identity = +-identityˡ , +-identityʳ }
      ; inverse = +-inverseˡ , +-inverseʳ
      ; ⁻¹-cong = -‿cong }
    ; comm = +-comm } }

-- Two identities used for the order.
telescope : ∀ x y z → (y - x) + (z - y) ≃ z - x
telescope x y z = begin
  (y - x) + (z - y)           ≈⟨ +-comm (y - x) (z - y) ⟩
  (z - y) + (y - x)           ≈⟨ +-assoc z (- y) (y - x) ⟩
  z + ((- y) + (y - x))       ≈⟨ +-cong (≃-refl {z}) (≃-sym (+-assoc (- y) y (- x))) ⟩
  z + (((- y) + y) + (- x))   ≈⟨ +-cong (≃-refl {z}) (+-cong (+-inverseˡ y) (≃-refl { - x})) ⟩
  z + (0ℝ + (- x))            ≈⟨ +-cong (≃-refl {z}) (+-identityˡ (- x)) ⟩
  z - x                       ∎
  where open ≃-Reasoning

+-sub-cancel : ∀ x y z → (y + z) - (x + z) ≃ y - x
+-sub-cancel x y z = begin
  (y + z) + (- (x + z))           ≈⟨ +-cong (≃-refl {y + z}) (-‿+ x z) ⟩
  (y + z) + ((- x) + (- z))       ≈⟨ +-cong (≃-refl {y + z}) (+-comm (- x) (- z)) ⟩
  (y + z) + ((- z) + (- x))       ≈⟨ +-assoc y z ((- z) + (- x)) ⟩
  y + (z + ((- z) + (- x)))       ≈⟨ +-cong (≃-refl {y}) (≃-sym (+-assoc z (- z) (- x))) ⟩
  y + ((z - z) + (- x))           ≈⟨ +-cong (≃-refl {y}) (+-cong (+-inverseʳ z) (≃-refl { - x})) ⟩
  y + (0ℝ + (- x))                ≈⟨ +-cong (≃-refl {y}) (+-identityˡ (- x)) ⟩
  y - x                           ∎
  where open ≃-Reasoning

-‿cong₂ : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → y - x ≃ y′ - x′
-‿cong₂ x≃x′ y≃y′ = +-cong y≃y′ (-‿cong x≃x′)

------------------------------------------------------------------------
-- 5. Positivity and order
------------------------------------------------------------------------

-- x is positive when some approximation is above its own error bound:
-- x n > 1/(n+1) for some n.  This is a *witness*, not a mere negation.
record Pos (x : ℝ) : Set where
  constructor pos
  field
    index : ℕ
    above : 1/suc index <q seq x index
open Pos public

-- x is non-negative when no approximation is below minus its error.
record NonNeg (x : ℝ) : Set where
  constructor nonneg
  field
    ≥-bound : ∀ n → -q (1/suc n) ≤q seq x n
open NonNeg public

infix 4 _<_ _≤_ _>_ _≥_

record _<_ (x y : ℝ) : Set where
  constructor <ʳ
  field
    pos-diff : Pos (y - x)
open _<_ public

record _≤_ (x y : ℝ) : Set where
  constructor ≤ʳ
  field
    nonneg-diff : NonNeg (y - x)
open _≤_ public

_>_ _≥_ : ℝ → ℝ → Set
x > y = y < x
x ≥ y = y ≤ x

------------------------------------------------------------------------
-- 5.1 Positive and non-negative reals

-- Bishop's Lemma 2.11: a real is positive exactly when its terms are
-- eventually bounded below by a positive rational.
record PosBound (x : ℝ) : Set where
  constructor posBound
  field
    margin     : ℚ
    margin-pos : 0ℚ <q margin
    start      : ℕ
    ≥margin    : ∀ n → start N.≤ n → margin ≤q seq x n
open PosBound public

Pos⇒PosBound : ∀ {x} → Pos x → PosBound x
Pos⇒PosBound {x} (pos k εk<xk) = posBound c 0<c N bnd
  where
    xk εk δ : ℚ
    xk = seq x k
    εk = 1/suc k
    δ  = xk +q (-q εk)
    0<δ : 0ℚ <q δ
    0<δ = <⇒0<+- εk<xk
    N : ℕ
    N = proj₁ (1/suc-< 0<δ)
    εN<δ : 1/suc N <q δ
    εN<δ = proj₂ (1/suc-< 0<δ)
    c : ℚ
    c = δ +q (-q (1/suc N))
    0<c : 0ℚ <q c
    0<c = <⇒0<+- εN<δ
    bnd : ∀ n → N N.≤ n → c ≤q seq x n
    bnd n N≤n = ≤-rearrange (Q.+-mono-≤ (upper (reg∼ x k n)) (1/suc-anti N≤n))
      (solveℚ #5 (λ xk xn ek en eN → ((xk ⊕ ⊝ ek) ⊕ ⊝ eN) ⊕ ((xn ⊕ (ek ⊕ en)) ⊕ eN) ≐ xn ⊕ (xk ⊕ en))
              Q.≈-refl xk (seq x n) εk (1/suc n) (1/suc N))

PosBound⇒Pos : ∀ {x} → PosBound x → Pos x
PosBound⇒Pos {x} (posBound c 0<c N bnd) =
  pos n (Q.≤-<-trans (1/suc-anti (N.m≤m+n j N)) (Q.<-≤-trans εj<c (bnd n N≤n)))
  where
    j n : ℕ
    j = proj₁ (1/suc-< 0<c)
    n = j N.+ N
    εj<c : 1/suc j <q c
    εj<c = proj₂ (1/suc-< 0<c)
    N≤n : N N.≤ n
    N≤n = ≡.subst (N N.≤_) (N.+-comm N j) (N.m≤m+n N j)

Pos⇒NonNeg : ∀ {x} → Pos x → NonNeg x
Pos⇒NonNeg {x} (pos k εk<xk) = nonneg λ n → Q.<⇒≤ (<-rearrange (+-mono-<-≤ εk<xk (upper (reg∼ x k n)))
  (solveℚ #4 (λ xk xn ek en → (⊝ en) ⊕ (xk ⊕ (xn ⊕ (ek ⊕ en))) ≐ xn ⊕ (ek ⊕ xk))
          Q.≈-refl (seq x k) (seq x n) (1/suc k) (1/suc n)))

Pos-resp-≃ : ∀ {x y} → x ≃ y → Pos x → Pos y
Pos-resp-≃ {x} {y} x≃y (pos k εk<xk) = pos m (<-rearrange
  (+-mono-<-≤ (+-mono-<-≤ small (upper (reg∼ x k m))) (upper (≃⇒∼ x≃y m)))
  (solveℚ #5 (λ xk xm ym ek em → em ⊕ (((xk ⊕ ⊝ ek) ⊕ (xm ⊕ (ek ⊕ em))) ⊕ (ym ⊕ (em ⊕ em)))
                               ≐ ym ⊕ ((κ (⁺ 4) ⊛ em ⊕ xk) ⊕ xm))
          Q.≈-refl (seq x k) (seq x m) (seq y m) (1/suc k) (1/suc m)))
  where
    0<δ : 0ℚ <q seq x k +q (-q (1/suc k))
    0<δ = <⇒0<+- εk<xk
    m : ℕ
    m = proj₁ (1/suc-small 3 0<δ)
    small : ↑ (⁺ 4) *q 1/suc m <q seq x k +q (-q (1/suc k))
    small = proj₂ (1/suc-small 3 0<δ)

NonNeg-resp-≃ : ∀ {x y} → x ≃ y → NonNeg x → NonNeg y
NonNeg-resp-≃ {x} {y} x≃y (nonneg h) = nonneg λ n → ≤-by-1/suc 3 λ m →
  Q.≤-resp-≈ Q.≈-refl (Q.+-cong (Q.≈-refl {seq y n}) (four (1/suc m))) (≤-rearrange
    (Q.+-mono-≤ (Q.+-mono-≤ (≥-‿⇒0≤+ (h m)) (upper (≃⇒∼ x≃y m))) (upper (reg∼ y m n)))
    (solveℚ #5 (λ xm ym yn em en → (⊝ en) ⊕ (((xm ⊕ em) ⊕ (ym ⊕ (em ⊕ em))) ⊕ (yn ⊕ (em ⊕ en)))
                                 ≐ (yn ⊕ (((em ⊕ em) ⊕ em) ⊕ em)) ⊕ ((κ 0ℤ ⊕ xm) ⊕ ym))
            Q.≈-refl (seq x m) (seq y m) (seq y n) (1/suc m) (1/suc n)))
  where
    four : ∀ e → ((e +q e) +q e) +q e ≈q ↑ (⁺ 4) *q e
    four e = solveℚ #1 (λ e → ((e ⊕ e) ⊕ e) ⊕ e ≐ κ (⁺ 4) ⊛ e) Q.≈-refl e

NonNeg-+ : ∀ {x y} → NonNeg x → NonNeg y → NonNeg (x + y)
NonNeg-+ {x} {y} (nonneg hx) (nonneg hy) = nonneg λ n →
  Q.≤-resp-≈ (eq n) Q.≈-refl (Q.+-mono-≤ (hx (odd n)) (hy (odd n)))
  where
    eq : ∀ n → (-q (1/suc (odd n))) +q (-q (1/suc (odd n))) ≈q -q (1/suc n)
    eq n = Q.≈-trans (solveℚ #1 (λ e → (⊝ e) ⊕ (⊝ e) ≐ ⊝ (e ⊕ e)) Q.≈-refl (1/suc (odd n)))
                     (Q.-‿cong (1/suc-odd n))

Pos-+-NonNeg : ∀ {x y} → Pos x → NonNeg y → Pos (x + y)
Pos-+-NonNeg {x} {y} (pos k εk<xk) (nonneg hy) = pos m (Q.<-resp-≈ (1/suc-odd m) Q.≈-refl (<-rearrange
  (+-mono-<-≤ (+-mono-<-≤ small′ (upper (reg∼ x k (odd m)))) (≥-‿⇒0≤+ (hy (odd m))))
  (solveℚ #5 (λ xk xo yo ek e → (e ⊕ e) ⊕ (((xk ⊕ ⊝ ek) ⊕ (xo ⊕ (ek ⊕ e))) ⊕ (yo ⊕ e))
                              ≐ (xo ⊕ yo) ⊕ (((((e ⊕ e) ⊕ e) ⊕ e) ⊕ xk) ⊕ κ 0ℤ))
          Q.≈-refl (seq x k) (seq x (odd m)) (seq y (odd m)) (1/suc k) (1/suc (odd m)))))
  where
    0<δ : 0ℚ <q seq x k +q (-q (1/suc k))
    0<δ = <⇒0<+- εk<xk
    m : ℕ
    m = proj₁ (1/suc-small 1 0<δ)
    small : ↑ (⁺ 2) *q 1/suc m <q seq x k +q (-q (1/suc k))
    small = proj₂ (1/suc-small 1 0<δ)
    e : ℚ
    e = 1/suc (odd m)
    small′ : ((e +q e) +q e) +q e <q seq x k +q (-q (1/suc k))
    small′ = Q.<-resp-≈ (Q.≈-trans (Q.*-cong (Q.≈-refl {↑ (⁺ 2)}) (Q.≈-sym (1/suc-odd m)))
                                   (solveℚ #1 (λ e → κ (⁺ 2) ⊛ (e ⊕ e) ≐ ((e ⊕ e) ⊕ e) ⊕ e) Q.≈-refl e))
                        Q.≈-refl small

Pos-+ : ∀ {x y} → Pos x → Pos y → Pos (x + y)
Pos-+ px py = Pos-+-NonNeg px (Pos⇒NonNeg py)

¬Pos0 : ¬ Pos 0ℝ
¬Pos0 (pos k εk<0) = Q.<-irrefl (Q.<-trans (1/suc-pos k) εk<0)

NonNeg0 : NonNeg 0ℝ
NonNeg0 = nonneg (λ n → Q.<⇒≤ (Q.<-resp-≈ Q.≈-refl Q.-0≈0 (Q.neg-anti-< (1/suc-pos n))))

-- Positivity and comparison with zero.
-0ℝ : - 0ℝ ≃ 0ℝ
-0ℝ = pointwise (λ _ → Q.-0≈0)

-0-identity : ∀ x → x - 0ℝ ≃ x
-0-identity x = ≃-trans (+-cong (≃-refl {x}) -0ℝ) (+-identityʳ x)

Pos⇒0< : ∀ {x} → Pos x → 0ℝ < x
Pos⇒0< {x} px = <ʳ (Pos-resp-≃ (≃-sym (-0-identity x)) px)

0<⇒Pos : ∀ {x} → 0ℝ < x → Pos x
0<⇒Pos {x} (<ʳ p) = Pos-resp-≃ (-0-identity x) p

NonNeg⇒0≤ : ∀ {x} → NonNeg x → 0ℝ ≤ x
NonNeg⇒0≤ {x} nx = ≤ʳ (NonNeg-resp-≃ (≃-sym (-0-identity x)) nx)

0≤⇒NonNeg : ∀ {x} → 0ℝ ≤ x → NonNeg x
0≤⇒NonNeg {x} (≤ʳ n) = NonNeg-resp-≃ (-0-identity x) n

------------------------------------------------------------------------
-- 5.2 The order relations

≤-resp-≃ : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x ≤ y → x′ ≤ y′
≤-resp-≃ x≃x′ y≃y′ (≤ʳ d) = ≤ʳ (NonNeg-resp-≃ (-‿cong₂ x≃x′ y≃y′) d)

<-resp-≃ : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x < y → x′ < y′
<-resp-≃ x≃x′ y≃y′ (<ʳ d) = <ʳ (Pos-resp-≃ (-‿cong₂ x≃x′ y≃y′) d)

≤-reflexive : ∀ {x y} → x ≃ y → x ≤ y
≤-reflexive {x} {y} x≃y =
  ≤ʳ (NonNeg-resp-≃ (≃-sym (≃-trans (-‿cong₂ (≃-refl {x}) (≃-sym x≃y)) (+-inverseʳ x))) NonNeg0)

≤-refl : ∀ {x} → x ≤ x
≤-refl = ≤-reflexive ≃-refl

≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
≤-trans {x} {y} {z} (≤ʳ yx) (≤ʳ zy) =
  ≤ʳ (NonNeg-resp-≃ (≃-trans (+-comm (z - y) (y - x)) (telescope x y z)) (NonNeg-+ zy yx))

<⇒≤ : ∀ {x y} → x < y → x ≤ y
<⇒≤ (<ʳ d) = ≤ʳ (Pos⇒NonNeg d)

<-irrefl : ∀ {x} → ¬ (x < x)
<-irrefl {x} (<ʳ d) = ¬Pos0 (Pos-resp-≃ (+-inverseʳ x) d)

<-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
<-≤-trans {x} {y} {z} (<ʳ yx) (≤ʳ zy) = <ʳ (Pos-resp-≃ (telescope x y z) (Pos-+-NonNeg yx zy))

≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
≤-<-trans {x} {y} {z} (≤ʳ yx) (<ʳ zy) =
  <ʳ (Pos-resp-≃ (≃-trans (+-comm (z - y) (y - x)) (telescope x y z)) (Pos-+-NonNeg zy yx))

<-trans : ∀ {x y z} → x < y → y < z → x < z
<-trans x<y y<z = <-≤-trans x<y (<⇒≤ y<z)

<-asym : ∀ {x y} → x < y → ¬ (y < x)
<-asym x<y y<x = <-irrefl (<-trans x<y y<x)

-- Antisymmetry: if x ≤ y and y ≤ x then x (2m+1) and y (2m+1) are within
-- 1/(m+1), for every m; compare x n and y n through them.
≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≃ y
≤-antisym {x} {y} (≤ʳ (nonneg hyx)) (≤ʳ (nonneg hxy)) = ≃-approx 1 bound
  where
    shift : ∀ {p q e} → -q e ≤q q +q (-q p) → p ≤q q +q e
    shift {p} {q} {e} h = ≤-rearrange h (solveℚ #3 (λ p q e → p ⊕ (q ⊕ ⊝ p) ≐ (q ⊕ e) ⊕ ⊝ e) Q.≈-refl p q e)
    mid : ∀ m → seq x (odd m) ∼[ 1/suc m ] seq y (odd m)
    mid m = close (shift (hyx m)) (shift (hxy m))
    bound : ∀ n m → seq x n ∼[ (1/suc n +q 1/suc n) +q ↑ (⁺ 2) *q 1/suc m ] seq y n
    bound n m = ∼-cong Q.≈-refl eq Q.≈-refl (∼-trans (∼-trans (reg∼ x n (odd m)) (mid m)) (reg∼ y (odd m) n))
      where
        a b e : ℚ
        a = 1/suc n
        b = 1/suc m
        e = 1/suc (odd m)
        eq : ((a +q e) +q b) +q (e +q a) ≈q (a +q a) +q ↑ (⁺ 2) *q b
        eq = Q.≈-trans (solveℚ #3 (λ a b e → ((a ⊕ e) ⊕ b) ⊕ (e ⊕ a) ≐ (a ⊕ a) ⊕ (b ⊕ (e ⊕ e))) Q.≈-refl a b e)
             (Q.≈-trans (Q.+-cong (Q.≈-refl {a +q a}) (Q.+-cong (Q.≈-refl {b}) (1/suc-odd m)))
                        (solveℚ #2 (λ a b → (a ⊕ a) ⊕ (b ⊕ b) ≐ (a ⊕ a) ⊕ κ (⁺ 2) ⊛ b) Q.≈-refl a b))

-- Compatibility with addition.
+-monoʳ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
+-monoʳ-≤ z {x} {y} (≤ʳ d) = ≤ʳ (NonNeg-resp-≃ (≃-sym (+-sub-cancel x y z)) d)

+-monoˡ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
+-monoˡ-≤ z {x} {y} x≤y = ≤-resp-≃ (+-comm x z) (+-comm y z) (+-monoʳ-≤ z x≤y)

+-monoʳ-< : ∀ z {x y} → x < y → x + z < y + z
+-monoʳ-< z {x} {y} (<ʳ d) = <ʳ (Pos-resp-≃ (≃-sym (+-sub-cancel x y z)) d)

+-monoˡ-< : ∀ z {x y} → x < y → z + x < z + y
+-monoˡ-< z {x} {y} x<y = <-resp-≃ (+-comm x z) (+-comm y z) (+-monoʳ-< z x<y)

+-mono-≤ : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → x + y ≤ x′ + y′
+-mono-≤ {x} {x′} {y} {y′} x≤x′ y≤y′ = ≤-trans (+-monoʳ-≤ y x≤x′) (+-monoˡ-≤ x′ y≤y′)

-- The embedding preserves and reflects the order.
ι-mono-< : ∀ {p q} → p <q q → ι p < ι q
ι-mono-< p<q = <ʳ (pos (proj₁ (1/suc-< (<⇒0<+- p<q))) (proj₂ (1/suc-< (<⇒0<+- p<q))))

ι-mono-≤ : ∀ {p q} → p ≤q q → ι p ≤ ι q
ι-mono-≤ {p} {q} p≤q = ≤ʳ (nonneg λ n → Q.≤-trans (Q.<⇒≤ (Q.<-resp-≈ Q.≈-refl Q.-0≈0 (Q.neg-anti-< (1/suc-pos n))))
  (≤-rearrange p≤q (solveℚ #2 (λ p q → κ 0ℤ ⊕ q ≐ (q ⊕ ⊝ p) ⊕ p) Q.≈-refl p q)))

ι-reflects-< : ∀ {p q} → ι p < ι q → p <q q
ι-reflects-< {p} {q} (<ʳ (pos k εk<)) = <-rearrange (Q.<-trans (1/suc-pos k) εk<)
  (solveℚ #2 (λ p q → p ⊕ (q ⊕ ⊝ p) ≐ q ⊕ κ 0ℤ) Q.≈-refl p q)

ι-reflects-≤ : ∀ {p q} → ι p ≤ ι q → p ≤q q
ι-reflects-≤ {p} {q} (≤ʳ (nonneg h)) = ≤-by-1/suc 0 λ j → ≤-rearrange (h j)
  (solveℚ #3 (λ p q e → p ⊕ (q ⊕ ⊝ p) ≐ (q ⊕ κ (⁺ 1) ⊛ e) ⊕ ⊝ e) Q.≈-refl p q (1/suc j))

------------------------------------------------------------------------
-- 5.3 Approximate splitting
--
-- Classically, the order of ℝ is total (Chapter 5 proves  x ≤ y ⊎ y ≤ x
-- with the law of excluded middle).  Constructively this is not
-- provable: deciding  x ≤ 0 ⊎ 0 ≤ x  for a real given by its sequence
-- would require inspecting infinitely many terms.  (Totality implies
-- the "lesser limited principle of omniscience" (LLPO) for sequences of
-- bits, which is not constructively provable.)
--
-- What *is* provable is cotransitivity: if x < y, then any z is either
-- above x or below y.  Since x < y is witnessed by a positive gap, one
-- finite approximation of z, compared (decidably!) with rationals, tells
-- which alternative holds; the two may well both be true.

cotransitive : ∀ {x y} → x < y → ∀ z → x < z ⊎ z < y
cotransitive {x} {y} (<ʳ (pos k εk<wk)) z = split ((c +q -q a) Q.≤? (1/suc m))
  where
    w : ℝ
    w = y - x
    0<δ : 0ℚ <q seq w k +q (-q (1/suc k))
    0<δ = <⇒0<+- εk<wk
    -- an index m whose error is a third of the gap
    m : ℕ
    m = proj₁ (1/suc-small 2 0<δ)
    small : ↑ (⁺ 3) *q 1/suc m <q seq w k +q (-q (1/suc k))
    small = proj₂ (1/suc-small 2 0<δ)
    small′ : (1/suc m +q 1/suc m) +q 1/suc m <q seq w k +q (-q (1/suc k))
    small′ = Q.<-resp-≈ (solveℚ #1 (λ e → κ (⁺ 3) ⊛ e ≐ (e ⊕ e) ⊕ e) Q.≈-refl (1/suc m)) Q.≈-refl small
    a b c : ℚ
    a = seq x (odd m)
    b = seq y (odd m)
    c = seq z (odd m)
    split : Dec (c +q -q a ≤q 1/suc m) → x < z ⊎ z < y
    split (no ¬c-a≤ε) = inj₁ (<ʳ (pos m (Q.≰⇒> ¬c-a≤ε)))
    split (yes c-a≤ε) = inj₂ (<ʳ (pos m (<-rearrange
      (+-mono-<-≤ (+-mono-<-≤ small′ (upper (reg∼ w k m))) c-a≤ε)
      (solveℚ #6 (λ wk a b c ek em → em ⊕ (((wk ⊕ ⊝ ek) ⊕ ((b ⊕ ⊝ a) ⊕ (ek ⊕ em))) ⊕ em)
                                   ≐ (b ⊕ ⊝ c) ⊕ ((((em ⊕ em) ⊕ em) ⊕ wk) ⊕ (c ⊕ ⊝ a)))
              Q.≈-refl (seq w k) a b c (1/suc k) (1/suc m)))))

-- The special case x = 0: for a positive x, any z is positive or below x.
cotransitive-0 : ∀ {x} → Pos x → ∀ z → Pos z ⊎ z < x
cotransitive-0 px z = Sum.map₁ 0<⇒Pos (cotransitive (Pos⇒0< px) z)

------------------------------------------------------------------------
-- Part II: multiplication, inverses, apartness
------------------------------------------------------------------------
------------------------------------------------------------------------
-- The real numbers as Cauchy sequences: multiplication and inverses
--
-- The multiplicative structure of the constructive reals of
-- Part I, following Bishop and Bridges (Constructive Analysis,
-- Chapter 2, §§2.5–2.9).  Everything is constructive (no postulate).
--
-- The product of two regular sequences cannot simply be taken term by
-- term: the error of x n · y n depends on the sizes of x and y.  Bishop
-- samples the factors further out, at an index that compensates for a
-- bound of both factors, and every real has such a bound, computed from
-- its first term.
--
-- Contents:
--   1. More rational toolkit: ∣ p · q ∣, products of close numbers
--   2. The canonical bound of a real
--   3. Multiplication
--   4. Approximations: a tool for proving identities
--   5. The ring laws; ℝ is a commutative ring
--   6. Products and the order
--   7. Apartness and the inverse
--   8. Why ℝ is not shown to be an ordered field
------------------------------------------------------------------------

------------------------------------------------------------------------
-- 1. More rational toolkit
------------------------------------------------------------------------

-- The absolute value of a non-negative rational is itself.
∣∣-id : ∀ {q} → 0ℚ ≤q q → ∣ q ∣ ≈q q
∣∣-id {q} 0≤q = Q.≤-antisym (∣∣-lub Q.≤-refl (Q.≤-trans (neg≤0 0≤q) 0≤q)) (∣∣-≥ q)

-- ∣ q ∣ is q or −q (the order of ℚ is decidable).
∣∣-cases : ∀ q → (∣ q ∣ ≈q q) ⊎ (∣ q ∣ ≈q -q q)
∣∣-cases q = helper (Q.≤-total 0ℚ q)
  where
    helper : 0ℚ ≤q q ⊎ q ≤q 0ℚ → (∣ q ∣ ≈q q) ⊎ (∣ q ∣ ≈q -q q)
    helper (inj₁ 0≤q) = inj₁ (∣∣-id 0≤q)
    helper (inj₂ q≤0) = inj₂ (Q.≈-trans (Q.≈-sym (∣-∣ q)) (∣∣-id (0≤-neg q≤0)))

-- A non-negative r that is q or −q is ∣ q ∣.
private
  ∣∣-of : ∀ {q r} → 0ℚ ≤q r → (r ≈q q) ⊎ (r ≈q -q q) → ∣ q ∣ ≈q r
  ∣∣-of 0≤r (inj₁ r≈q) = Q.≈-trans (∣∣-cong (Q.≈-sym r≈q)) (∣∣-id 0≤r)
  ∣∣-of {q} 0≤r (inj₂ r≈-q) =
    Q.≈-trans (Q.≈-sym (∣-∣ q)) (Q.≈-trans (∣∣-cong (Q.≈-sym r≈-q)) (∣∣-id 0≤r))

-- The absolute value is multiplicative.
∣*∣ : ∀ p q → ∣ p *q q ∣ ≈q ∣ p ∣ *q ∣ q ∣
∣*∣ p q = ∣∣-of (Q.nonneg*nonneg (∣∣-nonneg p) (∣∣-nonneg q)) (cases (∣∣-cases p) (∣∣-cases q))
  where
    cases : (∣ p ∣ ≈q p) ⊎ (∣ p ∣ ≈q -q p) → (∣ q ∣ ≈q q) ⊎ (∣ q ∣ ≈q -q q)
          → (∣ p ∣ *q ∣ q ∣ ≈q p *q q) ⊎ (∣ p ∣ *q ∣ q ∣ ≈q -q (p *q q))
    cases (inj₁ ep) (inj₁ eq) = inj₁ (Q.*-cong ep eq)
    cases (inj₁ ep) (inj₂ eq) = inj₂ (Q.≈-trans (Q.*-cong ep eq)
                                  (solveℚ #2 (λ p q → p ⊛ (⊝ q) ≐ ⊝ (p ⊛ q)) Q.≈-refl p q))
    cases (inj₂ ep) (inj₁ eq) = inj₂ (Q.≈-trans (Q.*-cong ep eq)
                                  (solveℚ #2 (λ p q → (⊝ p) ⊛ q ≐ ⊝ (p ⊛ q)) Q.≈-refl p q))
    cases (inj₂ ep) (inj₂ eq) = inj₁ (Q.≈-trans (Q.*-cong ep eq)
                                  (solveℚ #2 (λ p q → (⊝ p) ⊛ (⊝ q) ≐ p ⊛ q) Q.≈-refl p q))

-- Products of non-negative rationals are monotone.
*-mono-≤ : ∀ {p q r s} → 0ℚ ≤q p → 0ℚ ≤q r → p ≤q q → r ≤q s → p *q r ≤q q *q s
*-mono-≤ {p} {q} {r} {s} 0≤p 0≤r p≤q r≤s =
  Q.≤-trans (Q.*-monoʳ-≤-nonneg 0≤r p≤q)
            (Q.≤-resp-≈ (Q.*-comm r q) (Q.*-comm s q) (Q.*-monoʳ-≤-nonneg (Q.≤-trans 0≤p p≤q) r≤s))

-- A number close to b is not much larger than b in absolute value.
∼-abs : ∀ {a b e} → a ∼[ e ] b → ∣ a ∣ ≤q ∣ b ∣ +q e
∼-abs {a} {b} {e} (close u l) = ∣∣-lub
  (Q.≤-trans u (Q.+-monoˡ-≤ e (∣∣-≥ b)))
  (Q.≤-trans (≤-rearrange l (solveℚ #3 (λ a b e → (⊝ a) ⊕ (a ⊕ e) ≐ ((⊝ b) ⊕ e) ⊕ b) Q.≈-refl a b e))
             (Q.+-monoˡ-≤ e (∣∣-≥- b)))

-- The key estimate for products:
--   a b − c d = a (b − d) + d (a − c),
-- so if a is close to c and b to d, then a b is close to c d, with an
-- error controlled by bounds A ≥ ∣ a ∣ and B ≥ ∣ d ∣.
*-close : ∀ {a b c d e f A B} → ∣ a ∣ ≤q A → ∣ d ∣ ≤q B → a ∼[ e ] c → b ∼[ f ] d
        → a *q b ∼[ A *q f +q B *q e ] c *q d
*-close {a} {b} {c} {d} {e} {f} {A} {B} ∣a∣≤A ∣d∣≤B a∼c b∼d = ∣-∣≤⇒∼ (Q.≤-trans step₁ step₂)
  where
    eq : a *q b -q c *q d ≈q a *q (b -q d) +q d *q (a -q c)
    eq = Q.≈-trans (sub (a *q b) (c *q d))
         (Q.≈-trans (solveℚ #4 (λ a b c d → (a ⊛ b) ⊕ ⊝ (c ⊛ d) ≐ a ⊛ (b ⊕ ⊝ d) ⊕ d ⊛ (a ⊕ ⊝ c)) Q.≈-refl a b c d)
                    (Q.≈-sym (Q.+-cong (Q.*-cong (Q.≈-refl {a}) (sub b d)) (Q.*-cong (Q.≈-refl {d}) (sub a c)))))
    step₁ : ∣ a *q b -q c *q d ∣ ≤q ∣ a ∣ *q ∣ b -q d ∣ +q ∣ d ∣ *q ∣ a -q c ∣
    step₁ = Q.≤-trans (∣∣-mono eq)
              (Q.≤-resp-≈ Q.≈-refl (Q.+-cong (∣*∣ a (b -q d)) (∣*∣ d (a -q c))) (∣∣-triangle _ _))
    step₂ : ∣ a ∣ *q ∣ b -q d ∣ +q ∣ d ∣ *q ∣ a -q c ∣ ≤q A *q f +q B *q e
    step₂ = Q.+-mono-≤ (*-mono-≤ (∣∣-nonneg a) (∣∣-nonneg (b -q d)) ∣a∣≤A (∼⇒∣-∣≤ b∼d))
                       (*-mono-≤ (∣∣-nonneg d) (∣∣-nonneg (a -q c)) ∣d∣≤B (∼⇒∣-∣≤ a∼c))

------------------------------------------------------------------------
-- Scaled indices.  scale a n is chosen so that  scale a n + 1 =
-- (a + 1)(n + 1);  the error 1/(scale a n + 1) is therefore 1/(n+1)
-- divided by a + 1.  (By the definition of multiplication in Chapter 2,
-- suc (scale a n) and suc a * suc n are the same number.)

scale : ℕ → ℕ → ℕ
scale a n = n N.+ a N.* suc n

scale-≥ : ∀ a n → n N.≤ scale a n
scale-≥ a n = N.m≤m+n n (a N.* suc n)

scale-1/suc : ∀ a n → ↑ (⁺ suc a) *q 1/suc (scale a n) ≈q 1/suc n
scale-1/suc a n = begin
  A *q e                               ≈⟨ Q.≈-sym (Q.*-identityʳ (A *q e)) ⟩
  (A *q e) *q 1ℚ                       ≈⟨ Q.*-cong (Q.≈-refl {A *q e}) (Q.≈-sym (↑suc*1/suc n)) ⟩
  (A *q e) *q (B *q f)                 ≈⟨ solveℚ #4 (λ A B e f → (A ⊛ e) ⊛ (B ⊛ f) ≐ ((A ⊛ B) ⊛ e) ⊛ f) Q.≈-refl A B e f ⟩
  ((A *q B) *q e) *q f                 ≈⟨ Q.*-cong (Q.*-cong (Q.≈-sym AB) (Q.≈-refl {e})) (Q.≈-refl {f}) ⟩
  (↑ (⁺ suc (scale a n)) *q e) *q f    ≈⟨ Q.*-cong (↑suc*1/suc (scale a n)) (Q.≈-refl {f}) ⟩
  1ℚ *q f                              ≈⟨ Q.*-identityˡ f ⟩
  f                                    ∎
  where
    open Q.≈-Reasoning
    A B e f : ℚ
    A = ↑ (⁺ suc a)
    B = ↑ (⁺ suc n)
    e = 1/suc (scale a n)
    f = 1/suc n
    AB : ↑ (⁺ suc (scale a n)) ≈q A *q B
    AB = Q.≈-trans (Q.↑-cong (Z.≈-trans (Z.⁺-* (suc a) (suc n)) (Z.≈-sym (Z.*ᶜ≈* (⁺ suc a) (⁺ suc n)))))
                   (Q.↑-* (⁺ suc a) (⁺ suc n))

------------------------------------------------------------------------
-- 2. The canonical bound
------------------------------------------------------------------------

-- Every term of x is within 1/(n+1) + 1 ≤ 2 of x 0, so the natural
-- number K x above ∣ x 0 ∣ + 2 (Bishop's K_x) bounds all of them.  It is
-- computed from the first term alone.
-- (Opaque, so that the type checker never computes with it.)
opaque
  K : ℝ → ℕ
  K x = proj₁ (Q.archimedean (∣ seq x 0 ∣ +q (1ℚ +q 1ℚ)))

  K-bound : ∀ x n → ∣ seq x n ∣ ≤q ↑ (⁺ K x)
  K-bound x n = Q.<⇒≤ (Q.≤-<-trans le (proj₂ (Q.archimedean (∣ seq x 0 ∣ +q (1ℚ +q 1ℚ)))))
    where
      le : ∣ seq x n ∣ ≤q ∣ seq x 0 ∣ +q (1ℚ +q 1ℚ)
      le = Q.≤-trans (∼-abs (reg∼ x n 0))
                     (Q.+-monoʳ-≤ (∣ seq x 0 ∣) (Q.+-monoˡ-≤ (1/suc 0) (1/suc-anti {0} {n} N.z≤n)))

------------------------------------------------------------------------
-- 3. Multiplication
------------------------------------------------------------------------

-- A common bound of x and y:  k = K x + K y + 1.
k : ℝ → ℝ → ℚ
k x y = ↑ (⁺ suc (K x N.+ K y))

k-boundˡ : ∀ x y n → ∣ seq x n ∣ ≤q k x y
k-boundˡ x y n = Q.≤-trans (K-bound x n) (↑⁺-mono (N.≤-trans (N.m≤m+n (K x) (K y)) (N.n≤1+n _)))

k-boundʳ : ∀ x y n → ∣ seq y n ∣ ≤q k x y
k-boundʳ x y n = Q.≤-trans (K-bound y n)
  (↑⁺-mono (N.≤-trans (≡.subst (K y N.≤_) (N.+-comm (K y) (K x)) (N.m≤m+n (K y) (K x))) (N.n≤1+n _)))

-- The factors of the n-th term of x · y are sampled at the index
--   2k(n + 1) − 1,
-- whose error 1/(2k(n+1)) is the error 1/(n+1) divided by 2k.  (This is
-- Bishop's index 2kn, shifted to start at 0.)
mul-index : ℝ → ℝ → ℕ → ℕ
mul-index x y n = scale (odd (K x N.+ K y)) n

2k-index : ∀ x y n → (k x y +q k x y) *q 1/suc (mul-index x y n) ≈q 1/suc n
2k-index x y n = Q.≈-trans (Q.*-cong (Q.≈-sym (Q.↑-+ (⁺ suc s) (⁺ suc s))) (Q.≈-refl {1/suc (mul-index x y n)}))
                           (scale-1/suc (odd s) n)
  where
    s : ℕ
    s = K x N.+ K y

-- Products of terms of x and y, at arbitrary indices i and j.
mul-raw : ∀ x y i j → seq x i *q seq y i ∼[ (k x y +q k x y) *q 1/suc i +q (k x y +q k x y) *q 1/suc j ]
                      seq x j *q seq y j
mul-raw x y i j = ∼-cong Q.≈-refl eq Q.≈-refl
  (*-close (k-boundˡ x y i) (k-boundʳ x y j) (reg∼ x i j) (reg∼ y i j))
  where
    eq : k x y *q (1/suc i +q 1/suc j) +q k x y *q (1/suc i +q 1/suc j)
         ≈q (k x y +q k x y) *q 1/suc i +q (k x y +q k x y) *q 1/suc j
    eq = solveℚ #3 (λ c a b → c ⊛ (a ⊕ b) ⊕ c ⊛ (a ⊕ b) ≐ (c ⊕ c) ⊛ a ⊕ (c ⊕ c) ⊛ b) Q.≈-refl (k x y) (1/suc i) (1/suc j)

-- Bishop's product:  (x · y) n = x i · y i,  with i = 2k(n+1) − 1.
infixl 7 _*_

_*_ : ℝ → ℝ → ℝ
seq (x * y) n   = seq x (mul-index x y n) *q seq y (mul-index x y n)
reg (x * y) m n = ∼⇒∣-∣≤ (∼-cong Q.≈-refl (Q.+-cong (2k-index x y m) (2k-index x y n)) Q.≈-refl
                                (mul-raw x y (mul-index x y m) (mul-index x y n)))

-- The n-th term of x · y is close to the product of the m-th terms.
*-near : ∀ x y n m → seq (x * y) n ∼[ 1/suc n +q (k x y +q k x y) *q 1/suc m ] seq x m *q seq y m
*-near x y n m = ∼-cong Q.≈-refl (Q.+-cong (2k-index x y n) Q.≈-refl) Q.≈-refl (mul-raw x y (mul-index x y n) m)

------------------------------------------------------------------------
-- 4. Approximations
--
-- The two sides of an identity such as  (x · y) · z ≃ x · (y · z)  are
-- sampled at different indices, which depend on the bounds of the
-- factors.  Rather than comparing them directly, we compare both with
-- the same rational sequence,  m ↦ (x m · y m) · z m.
--
-- A rational sequence p approximates x when the n-th term of x is close
-- to p m, up to 1/(n+1) plus a constant multiple of 1/(m+1), for all n
-- and m; p must also be bounded.  Two reals approximated by the same
-- sequence are equal, and approximations are compatible with the
-- operations.  (This is a uniform version of Bishop's Lemma 2.3.)

record Approx (x : ℝ) (p : ℕ → ℚ) : Set where
  constructor approx
  field
    rate       : ℚ
    near       : ∀ n m → seq x n ∼[ 1/suc n +q rate *q 1/suc m ] p m
    size       : ℚ
    size-bound : ∀ m → ∣ p m ∣ ≤q size
open Approx public

-- A version of ≃-approx with an arbitrary rational constant.
≃-by : ∀ {x y} (C : ℚ) → (∀ n j → seq x n ∼[ (1/suc n +q 1/suc n) +q C *q 1/suc j ] seq y n) → x ≃ y
≃-by C h = ≃-approx c (λ n j → ∼-weaken (Q.+-monoʳ-≤ (1/suc n +q 1/suc n) (Q.*-monoʳ-≤-nonneg (1/suc-nonneg j) C≤))
                                         (h n j))
  where
    c : ℕ
    c = proj₁ (Q.archimedean C)
    C≤ : C ≤q ↑ (⁺ suc c)
    C≤ = Q.<⇒≤ (Q.<-≤-trans (proj₂ (Q.archimedean C)) (↑⁺-mono (N.n≤1+n c)))

-- Reals approximated by equal sequences are equal.
approx-≃ : ∀ {x y p q} → Approx x p → Approx y q → (∀ m → p m ≈q q m) → x ≃ y
approx-≃ {x} {y} {p} {q} ax ay p≈q = ≃-by (rate ax +q rate ay) λ n j →
  ∼-cong Q.≈-refl (eq n j) Q.≈-refl
    (∼-trans (∼-cong Q.≈-refl Q.≈-refl (p≈q j) (near ax n j)) (∼-sym (near ay n j)))
  where
    eq : ∀ n j → (1/suc n +q rate ax *q 1/suc j) +q (1/suc n +q rate ay *q 1/suc j)
                 ≈q (1/suc n +q 1/suc n) +q (rate ax +q rate ay) *q 1/suc j
    eq n j = solveℚ #4 (λ a C C′ b → (a ⊕ C ⊛ b) ⊕ (a ⊕ C′ ⊛ b) ≐ (a ⊕ a) ⊕ (C ⊕ C′) ⊛ b)
                       Q.≈-refl (1/suc n) (rate ax) (rate ay) (1/suc j)

-- Every real is approximated by its own terms, sampled at any indices
-- f m ≥ m.
approx-shift : ∀ x (f : ℕ → ℕ) → (∀ m → m N.≤ f m) → Approx x (λ m → seq x (f m))
approx-shift x f f≥ = approx 1ℚ near′ (↑ (⁺ K x)) (λ m → K-bound x (f m))
  where
    near′ : ∀ n m → seq x n ∼[ 1/suc n +q 1ℚ *q 1/suc m ] seq x (f m)
    near′ n m = ∼-weaken (Q.≤-resp-≈ Q.≈-refl (Q.+-cong (Q.≈-refl {1/suc n}) (Q.≈-sym (Q.*-identityˡ (1/suc m))))
                                     (Q.+-monoʳ-≤ (1/suc n) (1/suc-anti (f≥ m))))
                         (reg∼ x n (f m))

approx-self : ∀ x → Approx x (seq x)
approx-self x = approx-shift x (λ m → m) (λ m → N.≤-refl)

-- If x ≃ y, the terms of x approximate y.
≃⇒approx : ∀ {x y} → x ≃ y → Approx y (seq x)
≃⇒approx {x} {y} x≃y = approx (↑ (⁺ 3)) near′ (↑ (⁺ K x)) (K-bound x)
  where
    near′ : ∀ n m → seq y n ∼[ 1/suc n +q ↑ (⁺ 3) *q 1/suc m ] seq x m
    near′ n m = ∼-cong Q.≈-refl
      (solveℚ #2 (λ a b → (a ⊕ b) ⊕ (b ⊕ b) ≐ a ⊕ κ (⁺ 3) ⊛ b) Q.≈-refl (1/suc n) (1/suc m)) Q.≈-refl
      (∼-trans (reg∼ y n m) (∼-sym (≃⇒∼ x≃y m)))

approx-ι : ∀ q → Approx (ι q) (λ _ → q)
approx-ι q = approx 0ℚ (λ n m → ∼-refl (le n m)) ∣ q ∣ (λ _ → Q.≤-refl)
  where
    le : ∀ n m → 0ℚ ≤q 1/suc n +q 0ℚ *q 1/suc m
    le n m = Q.≤-resp-≈ Q.≈-refl (solveℚ #2 (λ a b → a ≐ a ⊕ κ 0ℤ ⊛ b) Q.≈-refl (1/suc n) (1/suc m))
                        (1/suc-nonneg n)

approx-+ : ∀ x y {p q} → Approx x p → Approx y q → Approx (x + y) (λ m → p m +q q m)
approx-+ x y {p} {q} ax ay = approx (rate ax +q rate ay) near′ (size ax +q size ay) bnd
  where
    near′ : ∀ n m → seq (x + y) n ∼[ 1/suc n +q (rate ax +q rate ay) *q 1/suc m ] p m +q q m
    near′ n m = ∼-cong Q.≈-refl eq Q.≈-refl (∼-+ (near ax (odd n) m) (near ay (odd n) m))
      where
        eq : (1/suc (odd n) +q rate ax *q 1/suc m) +q (1/suc (odd n) +q rate ay *q 1/suc m)
             ≈q 1/suc n +q (rate ax +q rate ay) *q 1/suc m
        eq = Q.≈-trans (solveℚ #4 (λ o C C′ b → (o ⊕ C ⊛ b) ⊕ (o ⊕ C′ ⊛ b) ≐ (o ⊕ o) ⊕ (C ⊕ C′) ⊛ b)
                                  Q.≈-refl (1/suc (odd n)) (rate ax) (rate ay) (1/suc m))
                       (Q.+-cong (1/suc-odd n) Q.≈-refl)
    bnd : ∀ m → ∣ p m +q q m ∣ ≤q size ax +q size ay
    bnd m = Q.≤-trans (∣∣-triangle (p m) (q m)) (Q.+-mono-≤ (size-bound ax m) (size-bound ay m))

approx-neg : ∀ x {p} → Approx x p → Approx (- x) (λ m → -q p m)
approx-neg x {p} ax = approx (rate ax) (λ n m → ∼-neg (near ax n m)) (size ax)
  (λ m → Q.≤-trans (∣∣-mono (Q.≈-refl { -q p m})) (Q.≤-resp-≈ (Q.≈-sym (∣-∣ (p m))) Q.≈-refl (size-bound ax m)))

approx-* : ∀ x y {p q} → Approx x p → Approx y q → Approx (x * y) (λ m → p m *q q m)
approx-* x y {p} {q} ax ay = approx R near′ (size ax *q size ay) bnd
  where
    c A B C C′ R : ℚ
    c  = k x y
    A  = ↑ (⁺ K x)
    B  = size ay
    C  = rate ax
    C′ = rate ay
    R  = (c +q c) +q (A *q (1ℚ +q C′) +q B *q (1ℚ +q C))
    -- x · y is close to x m · y m, which is close to p m · q m
    step : ∀ m → seq x m *q seq y m ∼[ A *q (1/suc m +q C′ *q 1/suc m) +q B *q (1/suc m +q C *q 1/suc m) ] p m *q q m
    step m = *-close (K-bound x m) (size-bound ay m) (near ax m m) (near ay m m)
    near′ : ∀ n m → seq (x * y) n ∼[ 1/suc n +q R *q 1/suc m ] p m *q q m
    near′ n m = ∼-cong Q.≈-refl eq Q.≈-refl (∼-trans (*-near x y n m) (step m))
      where
        eq : (1/suc n +q (c +q c) *q 1/suc m) +q (A *q (1/suc m +q C′ *q 1/suc m) +q B *q (1/suc m +q C *q 1/suc m))
             ≈q 1/suc n +q R *q 1/suc m
        eq = solveℚ #7 (λ a b c A B C C′ →
               (a ⊕ (c ⊕ c) ⊛ b) ⊕ (A ⊛ (b ⊕ C′ ⊛ b) ⊕ B ⊛ (b ⊕ C ⊛ b))
               ≐ a ⊕ ((c ⊕ c) ⊕ (A ⊛ (κ 1ℤ ⊕ C′) ⊕ B ⊛ (κ 1ℤ ⊕ C))) ⊛ b)
               Q.≈-refl (1/suc n) (1/suc m) c A B C C′
    bnd : ∀ m → ∣ p m *q q m ∣ ≤q size ax *q size ay
    bnd m = Q.≤-resp-≈ (Q.≈-sym (∣*∣ (p m) (q m))) Q.≈-refl
              (*-mono-≤ (∣∣-nonneg (p m)) (∣∣-nonneg (q m)) (size-bound ax m) (size-bound ay m))

------------------------------------------------------------------------
-- 5. The ring laws
--
-- Each law is reduced, through approximations, to the same law for the
-- rational terms.
------------------------------------------------------------------------

private
  module _ (x : ℝ) where
    ax : Approx x (seq x)
    ax = approx-self x

*-cong : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x * y ≃ x′ * y′
*-cong {x} {x′} {y} {y′} x≃x′ y≃y′ =
  approx-≃ (approx-* x y (ax x) (ax y)) (approx-* x′ y′ (≃⇒approx x≃x′) (≃⇒approx y≃y′)) (λ _ → Q.≈-refl)

*-comm : ∀ x y → x * y ≃ y * x
*-comm x y = approx-≃ (approx-* x y (ax x) (ax y)) (approx-* y x (ax y) (ax x)) (λ m → Q.*-comm (seq x m) (seq y m))

*-assoc : ∀ x y z → (x * y) * z ≃ x * (y * z)
*-assoc x y z = approx-≃ (approx-* (x * y) z (approx-* x y (ax x) (ax y)) (ax z))
                         (approx-* x (y * z) (ax x) (approx-* y z (ax y) (ax z)))
                         (λ m → Q.*-assoc (seq x m) (seq y m) (seq z m))

*-identityˡ : ∀ x → 1ℝ * x ≃ x
*-identityˡ x = approx-≃ (approx-* 1ℝ x (approx-ι 1ℚ) (ax x)) (ax x) (λ m → Q.*-identityˡ (seq x m))

*-identityʳ : ∀ x → x * 1ℝ ≃ x
*-identityʳ x = approx-≃ (approx-* x 1ℝ (ax x) (approx-ι 1ℚ)) (ax x) (λ m → Q.*-identityʳ (seq x m))

*-zeroˡ : ∀ x → 0ℝ * x ≃ 0ℝ
*-zeroˡ x = approx-≃ (approx-* 0ℝ x (approx-ι 0ℚ) (ax x)) (approx-ι 0ℚ) (λ m → Q.*-zeroˡ (seq x m))

*-zeroʳ : ∀ x → x * 0ℝ ≃ 0ℝ
*-zeroʳ x = approx-≃ (approx-* x 0ℝ (ax x) (approx-ι 0ℚ)) (approx-ι 0ℚ) (λ m → Q.*-zeroʳ (seq x m))

*-distribˡ-+ : ∀ x y z → x * (y + z) ≃ x * y + x * z
*-distribˡ-+ x y z = approx-≃ (approx-* x (y + z) (ax x) (approx-+ y z (ax y) (ax z)))
                              (approx-+ (x * y) (x * z) (approx-* x y (ax x) (ax y)) (approx-* x z (ax x) (ax z)))
                              (λ m → Q.*-distribˡ-+ (seq x m) (seq y m) (seq z m))

*-distribʳ-+ : ∀ x y z → (y + z) * x ≃ y * x + z * x
*-distribʳ-+ x y z = approx-≃ (approx-* (y + z) x (approx-+ y z (ax y) (ax z)) (ax x))
                              (approx-+ (y * x) (z * x) (approx-* y x (ax y) (ax x)) (approx-* z x (ax z) (ax x)))
                              (λ m → Q.*-distribʳ-+ (seq x m) (seq y m) (seq z m))

*-negˡ : ∀ x y → (- x) * y ≃ - (x * y)
*-negˡ x y = approx-≃ (approx-* (- x) y (approx-neg x (ax x)) (ax y)) (approx-neg (x * y) (approx-* x y (ax x) (ax y)))
                      (λ m → solveℚ #2 (λ a b → (⊝ a) ⊛ b ≐ ⊝ (a ⊛ b)) Q.≈-refl (seq x m) (seq y m))

*-negʳ : ∀ x y → x * (- y) ≃ - (x * y)
*-negʳ x y = approx-≃ (approx-* x (- y) (ax x) (approx-neg y (ax y))) (approx-neg (x * y) (approx-* x y (ax x) (ax y)))
                      (λ m → solveℚ #2 (λ a b → a ⊛ (⊝ b) ≐ ⊝ (a ⊛ b)) Q.≈-refl (seq x m) (seq y m))

-- The embedding of ℚ preserves products.
ι-* : ∀ p q → ι (p *q q) ≃ ι p * ι q
ι-* p q = approx-≃ (approx-ι (p *q q)) (approx-* (ι p) (ι q) (approx-ι p) (approx-ι q)) (λ _ → Q.≈-refl)

-- ℝ is a commutative ring of the standard library.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)

ℝ-commutativeRing : CommutativeRing 0ℓ 0ℓ
ℝ-commutativeRing = record
  { Carrier = ℝ ; _≈_ = _≃_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℝ ; 1# = 1ℝ
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = AbelianGroup.isAbelianGroup ℝ-+-abelianGroup
      ; *-cong = *-cong
      ; *-assoc = *-assoc
      ; *-identity = *-identityˡ , *-identityʳ
      ; distrib = *-distribˡ-+ , *-distribʳ-+ }
    ; *-comm = *-comm } }

------------------------------------------------------------------------
-- 6. Products and the order
------------------------------------------------------------------------

-- Products of positive reals are positive: if x m ≥ a and y m ≥ b from
-- some point on, then the terms of x · y are eventually ≥ a · b.
PosBound-* : ∀ {x y} → PosBound x → PosBound y → PosBound (x * y)
PosBound-* {x} {y} (posBound a 0<a N hx) (posBound b 0<b M hy) =
  posBound (a *q b) (Q.pos*pos 0<a 0<b) (N N.+ M) bnd
  where
    bnd : ∀ n → N N.+ M N.≤ n → a *q b ≤q seq (x * y) n
    bnd n le = *-mono-≤ (Q.<⇒≤ 0<a) (Q.<⇒≤ 0<b) (hx i N≤i) (hy i M≤i)
      where
        i : ℕ
        i = mul-index x y n
        N≤i : N N.≤ i
        N≤i = N.≤-trans (N.≤-trans (N.m≤m+n N M) le) (scale-≥ (odd (K x N.+ K y)) n)
        M≤i : M N.≤ i
        M≤i = N.≤-trans (N.≤-trans (≡.subst (M N.≤_) (N.+-comm M N) (N.m≤m+n M N)) le) (scale-≥ (odd (K x N.+ K y)) n)

Pos-* : ∀ {x y} → Pos x → Pos y → Pos (x * y)
Pos-* {x} {y} px py = PosBound⇒Pos (PosBound-* {x} {y} (Pos⇒PosBound px) (Pos⇒PosBound py))

-- If a, b ≥ −e and ∣ a ∣, ∣ b ∣ ≤ B, then a · b ≥ −B·e.  (Three cases,
-- according to the signs of a and b, which are decidable.)
private
  mixed : ∀ {a b e B} → 0ℚ ≤q e → 0ℚ ≤q a → -q e ≤q b → a ≤q B → -q (B *q e) ≤q a *q b
  mixed {a} {b} {e} {B} 0≤e 0≤a b≥ a≤B = ≤-rearrange
    (Q.+-mono-≤ (Q.*-monoʳ-≤-nonneg 0≤a b≥) (Q.*-monoʳ-≤-nonneg 0≤e a≤B))
    (solveℚ #4 (λ a b e B → ⊝ (B ⊛ e) ⊕ (b ⊛ a ⊕ B ⊛ e) ≐ a ⊛ b ⊕ ((⊝ e) ⊛ a ⊕ a ⊛ e)) Q.≈-refl a b e B)

  prod-lower : ∀ {a b e B} → 0ℚ ≤q e → -q e ≤q a → -q e ≤q b → ∣ a ∣ ≤q B → ∣ b ∣ ≤q B
             → -q (B *q e) ≤q a *q b
  prod-lower {a} {b} {e} {B} 0≤e a≥ b≥ ∣a∣≤B ∣b∣≤B = by-a (Q.≤-total 0ℚ a)
    where
      by-b : b ≤q 0ℚ ⊎ 0ℚ ≤q b → a ≤q 0ℚ → -q (B *q e) ≤q a *q b
      by-b (inj₂ 0≤b) _ = Q.≤-resp-≈ Q.≈-refl (Q.*-comm b a)
                            (mixed 0≤e 0≤b a≥ (Q.≤-trans (∣∣-≥ b) ∣b∣≤B))
      by-b (inj₁ b≤0) a≤0 = Q.≤-trans (neg≤0 (Q.nonneg*nonneg (Q.≤-trans (∣∣-nonneg a) ∣a∣≤B) 0≤e))
        (Q.≤-resp-≈ Q.≈-refl (solveℚ #2 (λ a b → (⊝ a) ⊛ (⊝ b) ≐ a ⊛ b) Q.≈-refl a b)
                    (Q.nonneg*nonneg (0≤-neg a≤0) (0≤-neg b≤0)))
      by-a : 0ℚ ≤q a ⊎ a ≤q 0ℚ → -q (B *q e) ≤q a *q b
      by-a (inj₁ 0≤a) = mixed 0≤e 0≤a b≥ (Q.≤-trans (∣∣-≥ a) ∣a∣≤B)
      by-a (inj₂ a≤0) = by-b (Q.≤-total b 0ℚ) a≤0

-- Products of non-negative reals are non-negative.
NonNeg-* : ∀ {x y} → NonNeg x → NonNeg y → NonNeg (x * y)
NonNeg-* {x} {y} (nonneg hx) (nonneg hy) = nonneg λ n →
  Q.≤-trans (Q.neg-anti-≤ (le n))
            (prod-lower (1/suc-nonneg (i n)) (hx (i n)) (hy (i n)) (k-boundˡ x y (i n)) (k-boundʳ x y (i n)))
  where
    i : ℕ → ℕ
    i = mul-index x y
    -- k / (i + 1) ≤ 2k / (i + 1) = 1/(n+1)
    le : ∀ n → k x y *q 1/suc (i n) ≤q 1/suc n
    le n = Q.≤-trans
      (Q.≤-resp-≈ (Q.+-identityʳ t) (solveℚ #2 (λ c e → c ⊛ e ⊕ c ⊛ e ≐ (c ⊕ c) ⊛ e) Q.≈-refl (k x y) (1/suc (i n)))
                  (Q.+-monoʳ-≤ t (Q.nonneg*nonneg (Q.≤-trans (∣∣-nonneg (seq x 0)) (k-boundˡ x y 0)) (1/suc-nonneg (i n)))))
      (Q.≤-reflexive (2k-index x y n))
      where
        t : ℚ
        t = k x y *q 1/suc (i n)

0<-* : ∀ {x y} → 0ℝ < x → 0ℝ < y → 0ℝ < x * y
0<-* {x} {y} 0<x 0<y = Pos⇒0< (Pos-* {x} {y} (0<⇒Pos 0<x) (0<⇒Pos 0<y))

0≤-* : ∀ {x y} → 0ℝ ≤ x → 0ℝ ≤ y → 0ℝ ≤ x * y
0≤-* {x} {y} 0≤x 0≤y = NonNeg⇒0≤ (NonNeg-* {x} {y} (0≤⇒NonNeg 0≤x) (0≤⇒NonNeg 0≤y))

------------------------------------------------------------------------
-- 7. Apartness and the inverse
------------------------------------------------------------------------

-- Inverses of rationals, for an arbitrary a′ with a · a′ = 1 (so that
-- no case analysis ever happens on an expression a ⁻¹).
private
  -- if 0 < c ≤ a, then a⁻¹ ≤ c⁻¹
  inv-≤ : ∀ {a a′ c c′} → 0ℚ <q c → c ≤q a → a *q a′ ≈q 1ℚ → c *q c′ ≈q 1ℚ → a′ ≤q c′
  inv-≤ {a} {a′} {c} {c′} 0<c c≤a aa′ cc′ =
    Q.≤-resp-≈ e₁ e₂ (Q.*-monoʳ-≤-nonneg (Q.nonneg*nonneg (Q.<⇒≤ 0<a′) (Q.<⇒≤ 0<c′)) c≤a)
    where
      0<a′ : 0ℚ <q a′
      0<a′ = Q.pos-inverse (Q.<-≤-trans 0<c c≤a) aa′
      0<c′ : 0ℚ <q c′
      0<c′ = Q.pos-inverse 0<c cc′
      e₁ : c *q (a′ *q c′) ≈q a′
      e₁ = Q.≈-trans (solveℚ #3 (λ c a′ c′ → c ⊛ (a′ ⊛ c′) ≐ a′ ⊛ (c ⊛ c′)) Q.≈-refl c a′ c′)
                     (Q.≈-trans (Q.*-cong (Q.≈-refl {a′}) cc′) (Q.*-identityʳ a′))
      e₂ : a *q (a′ *q c′) ≈q c′
      e₂ = Q.≈-trans (solveℚ #3 (λ a a′ c′ → a ⊛ (a′ ⊛ c′) ≐ (a ⊛ a′) ⊛ c′) Q.≈-refl a a′ c′)
                     (Q.≈-trans (Q.*-cong aa′ (Q.≈-refl {c′})) (Q.*-identityˡ c′))

  -- if a, b ≥ c > 0, then  ∣ a⁻¹ − b⁻¹ ∣ = ∣ a − b ∣ / (a b) ≤ ∣ a − b ∣ / c²
  inv-diff : ∀ {a a′ b b′ c c′} → 0ℚ <q c → c ≤q a → c ≤q b
           → a *q a′ ≈q 1ℚ → b *q b′ ≈q 1ℚ → c *q c′ ≈q 1ℚ
           → ∣ a′ -q b′ ∣ ≤q ∣ a -q b ∣ *q (c′ *q c′)
  inv-diff {a} {a′} {b} {b′} {c} {c′} 0<c c≤a c≤b aa′ bb′ cc′ =
    Q.≤-trans (∣∣-mono eq)
      (Q.≤-resp-≈ (Q.≈-sym (Q.≈-trans (∣-∣ _) (Q.≈-trans (∣*∣ (a -q b) (a′ *q b′))
                                                         (Q.*-cong (Q.≈-refl {∣ a -q b ∣}) (∣*∣ a′ b′)))))
                  Q.≈-refl
                  (*-mono-≤ (∣∣-nonneg (a -q b)) (Q.nonneg*nonneg (∣∣-nonneg a′) (∣∣-nonneg b′)) Q.≤-refl
                            (*-mono-≤ (∣∣-nonneg a′) (∣∣-nonneg b′) (bound-a′ c≤a aa′) (bound-a′ c≤b bb′))))
    where
      bound-a′ : ∀ {d d′} → c ≤q d → d *q d′ ≈q 1ℚ → ∣ d′ ∣ ≤q c′
      bound-a′ c≤d dd′ = Q.≤-resp-≈ (Q.≈-sym (∣∣-id (Q.<⇒≤ (Q.pos-inverse (Q.<-≤-trans 0<c c≤d) dd′)))) Q.≈-refl
                                    (inv-≤ 0<c c≤d dd′ cc′)
      -- a′ − b′ = a′ (b b′) − b′ (a a′) = −((a − b) (a′ b′))
      eq : a′ -q b′ ≈q -q ((a -q b) *q (a′ *q b′))
      eq = Q.≈-trans (sub a′ b′)
           (Q.≈-trans (Q.+-cong (Q.≈-sym (Q.≈-trans (Q.*-cong (Q.≈-refl {a′}) bb′) (Q.*-identityʳ a′)))
                                (Q.-‿cong (Q.≈-sym (Q.≈-trans (Q.*-cong (Q.≈-refl {b′}) aa′) (Q.*-identityʳ b′)))))
           (Q.≈-trans (solveℚ #4 (λ a a′ b b′ → a′ ⊛ (b ⊛ b′) ⊕ ⊝ (b′ ⊛ (a ⊛ a′)) ≐ ⊝ ((a ⊕ ⊝ b) ⊛ (a′ ⊛ b′)))
                                 Q.≈-refl a a′ b b′)
                      (Q.-‿cong (Q.*-cong (Q.≈-sym (sub a b)) (Q.≈-refl {a′ *q b′})))))

-- Bishop's Lemma 2.9, adapted.  Let x m ≥ c > 0 for all m ≥ N (a
-- PosBound), and let L be a natural number above 1/c².  The inverse of
-- x is the sequence
--     (x⁻¹) n = 1 / x i,   with  i = (L + 1)(n + 1) − 1 + N,
-- regular because  ∣ 1/x i − 1/x j ∣ ≤ ∣ x i − x j ∣ / c².
module Inverse (x : ℝ) (b : PosBound x) where

  c c⁻¹ : ℚ
  c   = margin b
  c⁻¹ = Q._⁻¹ c {Q.pos⇒≉0 (margin-pos b)}

  cc⁻¹ : c *q c⁻¹ ≈q 1ℚ
  cc⁻¹ = Q.*-inverseʳ c {Q.pos⇒≉0 (margin-pos b)}

  L : ℕ
  L = proj₁ (Q.archimedean (c⁻¹ *q c⁻¹))

  c⁻²≤L : c⁻¹ *q c⁻¹ ≤q ↑ (⁺ suc L)
  c⁻²≤L = Q.<⇒≤ (Q.<-≤-trans (proj₂ (Q.archimedean (c⁻¹ *q c⁻¹))) (↑⁺-mono (N.n≤1+n L)))

  -- the sampling index
  ix : ℕ → ℕ
  ix n = scale L n N.+ start b

  ix-≥ : ∀ n → n N.≤ ix n
  ix-≥ n = N.≤-trans (scale-≥ L n) (N.m≤m+n (scale L n) (start b))

  c≤x : ∀ n → c ≤q seq x (ix n)
  c≤x n = ≥margin b (ix n) (≡.subst (start b N.≤_) (N.+-comm (start b) (scale L n)) (N.m≤m+n (start b) (scale L n)))

  0<x : ∀ n → 0ℚ <q seq x (ix n)
  0<x n = Q.<-≤-trans (margin-pos b) (c≤x n)

  term : ℕ → ℚ
  term n = Q._⁻¹ (seq x (ix n)) {Q.pos⇒≉0 (0<x n)}

  term-inv : ∀ n → seq x (ix n) *q term n ≈q 1ℚ
  term-inv n = Q.*-inverseʳ (seq x (ix n)) {Q.pos⇒≉0 (0<x n)}

  term-reg : ∀ m n → ∣ term m -q term n ∣ ≤q 1/suc m +q 1/suc n
  term-reg m n = Q.≤-trans (inv-diff (margin-pos b) (c≤x m) (c≤x n) (term-inv m) (term-inv n) cc⁻¹)
                           (Q.≤-trans (*-mono-≤ (∣∣-nonneg _) 0≤c⁻² (reg x (ix m) (ix n)) c⁻²≤L) le)
    where
      0≤c⁻² : 0ℚ ≤q c⁻¹ *q c⁻¹
      0≤c⁻² = Q.nonneg*nonneg (Q.<⇒≤ (Q.pos-inverse (margin-pos b) cc⁻¹)) (Q.<⇒≤ (Q.pos-inverse (margin-pos b) cc⁻¹))
      A : ℚ
      A = ↑ (⁺ suc L)
      le : (1/suc (ix m) +q 1/suc (ix n)) *q A ≤q 1/suc m +q 1/suc n
      le = Q.≤-resp-≈ Q.≈-refl
        (Q.≈-trans (solveℚ #3 (λ e f A → (e ⊕ f) ⊛ A ≐ A ⊛ e ⊕ A ⊛ f) Q.≈-refl (1/suc (scale L m)) (1/suc (scale L n)) A)
                   (Q.+-cong (scale-1/suc L m) (scale-1/suc L n)))
        (Q.*-monoʳ-≤-nonneg (↑⁺-mono {0} {suc L} N.z≤n)
          (Q.+-mono-≤ (1/suc-anti (N.m≤m+n (scale L m) (start b))) (1/suc-anti (N.m≤m+n (scale L n) (start b)))))

  inverse : ℝ
  seq inverse = term
  reg inverse = term-reg

-- The inverse of a positive real.
inv⁺ : (x : ℝ) → Pos x → ℝ
inv⁺ x px = Inverse.inverse x (Pos⇒PosBound px)

*-inverse⁺ : ∀ x (px : Pos x) → x * inv⁺ x px ≃ 1ℝ
*-inverse⁺ x px = approx-≃ (approx-* x inverse (approx-shift x ix ix-≥) (approx-self inverse)) (approx-ι 1ℚ) term-inv
  where open Inverse x (Pos⇒PosBound px)

-- Apartness: x # y when x and y are separated by a positive gap.  This,
-- not ¬ (x ≃ y), is the constructive notion of being different.
infix 4 _#_

_#_ : ℝ → ℝ → Set
x # y = x < y ⊎ y < x

#-sym : ∀ {x y} → x # y → y # x
#-sym (inj₁ x<y) = inj₂ x<y
#-sym (inj₂ y<x) = inj₁ y<x

-- Apart reals are different; the converse is not constructively
-- provable (it is Markov's principle).
#⇒≄ : ∀ {x y} → x # y → ¬ (x ≃ y)
#⇒≄ (inj₁ x<y) x≃y = <-irrefl (<-resp-≃ ≃-refl (≃-sym x≃y) x<y)
#⇒≄ (inj₂ y<x) x≃y = <-irrefl (<-resp-≃ ≃-refl x≃y y<x)

-- x # 0 means that x or −x is positive.
private
  neg-pos : ∀ {x} → x < 0ℝ → Pos (- x)
  neg-pos {x} (<ʳ d) = Pos-resp-≃ (+-identityˡ (- x)) d

#0⇒Pos : ∀ {x} → x # 0ℝ → Pos x ⊎ Pos (- x)
#0⇒Pos (inj₁ x<0) = inj₂ (neg-pos x<0)
#0⇒Pos (inj₂ 0<x) = inj₁ (0<⇒Pos 0<x)

private
  neg-inverse : ∀ x w → (- x) * w ≃ 1ℝ → x * (- w) ≃ 1ℝ
  neg-inverse x w h = ≃-trans (*-negʳ x w) (≃-trans (≃-sym (*-negˡ x w)) h)

-- The inverse of a real apart from 0:  x⁻¹ = −((−x)⁻¹) when x < 0.
-- (Built together with its correctness proof, so that the type checker
-- never has to compare two products of reals.)
inverse-of : (x : ℝ) → x # 0ℝ → Σ[ y ∈ ℝ ] (x * y ≃ 1ℝ)
inverse-of x (inj₁ x<0) = - inv⁺ (- x) (neg-pos x<0) ,
                          neg-inverse x (inv⁺ (- x) (neg-pos x<0)) (*-inverse⁺ (- x) (neg-pos x<0))
inverse-of x (inj₂ 0<x) = inv⁺ x (0<⇒Pos 0<x) , *-inverse⁺ x (0<⇒Pos 0<x)

inv : (x : ℝ) → x # 0ℝ → ℝ
inv x x#0 = proj₁ (inverse-of x x#0)

*-inverseʳ : ∀ x (x#0 : x # 0ℝ) → x * inv x x#0 ≃ 1ℝ
*-inverseʳ x x#0 = proj₂ (inverse-of x x#0)

*-inverseˡ : ∀ x (x#0 : x # 0ℝ) → inv x x#0 * x ≃ 1ℝ
*-inverseˡ x x#0 = ≃-trans (*-comm (inv x x#0) x) (*-inverseʳ x x#0)

-- 0 and 1 are apart, hence different.
0<1 : 0ℝ < 1ℝ
0<1 = ι-mono-< Q.0<1

0#1 : 0ℝ # 1ℝ
0#1 = inj₁ 0<1

0≄1 : ¬ (0ℝ ≃ 1ℝ)
0≄1 = #⇒≄ 0#1

------------------------------------------------------------------------
-- 8. Why ℝ is not shown to be an ordered field
--
-- Chapter 4 defines an ordered field (IsOrderedField) by two demands
-- that are not constructively provable for these reals:
--
--   * ≤-totalᶠ : ∀ x y → x ≤ y ⊎ y ≤ x.  Deciding x ≤ 0 ⊎ 0 ≤ x for a
--     regular sequence would require inspecting infinitely many terms
--     (see the comment on approximate splitting in Part I, 5.3); in
--     its place we have cotransitivity,  x < y → x < z ⊎ z < y.
--
--   * *-inverseᶠ : ∀ x → ¬ (x ≃ 0) → ∃[ y ] (x * y ≃ 1).  To invert x
--     we must find an n with ∣ x n ∣ > 1/(n+1), and ¬ (x ≃ 0) only says
--     that such an n cannot fail to exist.  Turning this double negation
--     into an actual n is Markov's principle, which is not provable in
--     Agda without postulates.
--
-- The constructive replacement is a *Heyting field*: a commutative ring
-- (ℝ-commutativeRing) with an apartness relation _#_ such that 0 # 1
-- and every x # 0 is invertible (inv, *-inverseʳ).  Apartness implies
-- inequality (#⇒≄), but not conversely.  With excluded middle both
-- missing properties follow, and Chapter 5 shows that the Dedekind reals
-- then form an ordered field.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- Part III: completeness
------------------------------------------------------------------------
------------------------------------------------------------------------
-- The completeness of the Cauchy reals, constructively
--
-- Bishop and Bridges, Constructive Analysis, Chapter 2, §2.6.  We prove
-- that every Cauchy sequence of real numbers *with a modulus of
-- convergence* has a limit, without any choice principle or excluded
-- middle.
--
-- Contrast with Chapter 5.  There, ℝ was the set of Dedekind cuts and
-- completeness was the *least-upper-bound property*: every non-empty set
-- of reals that is bounded above has a supremum.  Its proof needed the
-- law of excluded middle (postulated in Classical.agda), both to show
-- that the union of the cuts is again a cut and as a form of
-- propositional resizing.  For these Cauchy reals the
-- least-upper-bound property is not provable constructively: it would
-- let us decide, e.g., for a sequence of bits b, whether the supremum of
-- {b 0, b 1, …} is 0 or 1, i.e. whether b contains a 1 (an instance of
-- the "limited principle of omniscience").  What *does* hold
-- constructively is Cauchy completeness, proved below.
--
-- The modulus is essential.  A Cauchy sequence is given here together
-- with a function k ↦ modulus k telling, for each precision 1/(k+1),
-- from which index on the terms are that close.  If we only knew that
-- "for every k there exists such an index", turning this into a function
-- (which is what the construction of the limit needs) would require the
-- axiom of countable choice.  In a constructive reading the existence
-- proof already *is* a function, so nothing is lost by asking for it.
--
-- Contents:
--   1. Distance bounds between reals: x ≈[ ε ] y
--   2. Every real is the limit of its rational approximations
--   3. Density of ℚ and the Archimedean property
--   4. Cauchy sequences and convergence
--   5. The completeness theorem and the uniqueness of limits
------------------------------------------------------------------------

------------------------------------------------------------------------
-- 0. Auxiliary facts about ℚ and ℕ

private
  -- a + b ≤ c  ⇒  a ≤ c − b
  move : ∀ {a b c} → a +q b ≤q c → a ≤q c +q -q b
  move {a} {b} {c} h = ≤-rearrange h (solveℚ #3 (λ a b c → a ⊕ c ≐ (c ⊕ ⊝ b) ⊕ (a ⊕ b)) Q.≈-refl a b c)

  -- multiplying an inequality by a positive integer constant
  scale-≤ : ∀ k {a b} → a ≤q b → ↑ (⁺ suc k) *q a ≤q ↑ (⁺ suc k) *q b
  scale-≤ k {a} {b} a≤b = Q.≤-resp-≈ (Q.*-comm a κ′) (Q.*-comm b κ′) (Q.*-monoʳ-≤-nonneg 0≤κ′ a≤b)
    where
      κ′ : ℚ
      κ′ = ↑ (⁺ suc k)
      0≤κ′ : 0ℚ ≤q κ′
      0≤κ′ = Q.<⇒≤ (Q.num>0⇒0< {κ′} (Z.⁺suc-pos k))

  -- 1/(2n+2) ≤ 1/(n+1)
  1/suc-odd-≤ : ∀ n → 1/suc (odd n) ≤q 1/suc n
  1/suc-odd-≤ n = 1/suc-anti (odd-≥ n)

  -- j ≤ j + N  and  N ≤ j + N
  ≤+ʳ : ∀ j N → N N.≤ j N.+ N
  ≤+ʳ j N = ≡.subst (N N.≤_) (N.+-comm N j) (N.m≤m+n N j)

------------------------------------------------------------------------
-- 1. Distance bounds
--
-- x ≈[ ε ] y  says that x and y are at distance at most ε (a rational).
-- We state it on the approximating sequences: the n-th terms are within
-- ε plus their combined error 2/(n+1).  This is Bishop's criterion for
-- ∣ x − y ∣ ≤ ε, and it is equivalent to the order-based formulation
--
--     x ≈ᵒ[ ε ] y   =   − ε ≤ x − y   and   x − y ≤ ε
--
-- (see ≈⇒≈ᵒ and ≈ᵒ⇒≈ below), but much easier to compute with.

infix 4 _≈[_]_ _≈ᵒ[_]_

record _≈[_]_ (x : ℝ) (ε : ℚ) (y : ℝ) : Set where
  constructor within
  field
    near-bound : ∀ n → seq x n ∼[ ε +q (1/suc n +q 1/suc n) ] seq y n
open _≈[_]_ public

_≈ᵒ[_]_ : ℝ → ℚ → ℝ → Set
x ≈ᵒ[ ε ] y = (- ι ε ≤ x - y) × (x - y ≤ ι ε)

≈-sym : ∀ {x y ε} → x ≈[ ε ] y → y ≈[ ε ] x
≈-sym (within h) = within (λ n → ∼-sym (h n))

≈-weaken : ∀ {x y ε δ} → ε ≤q δ → x ≈[ ε ] y → x ≈[ δ ] y
≈-weaken ε≤δ (within h) = within (λ n → ∼-weaken (Q.+-monoˡ-≤ (1/suc n +q 1/suc n) ε≤δ) (h n))

≈-cong-ε : ∀ {x y ε δ} → ε ≈q δ → x ≈[ ε ] y → x ≈[ δ ] y
≈-cong-ε ε≈δ (within h) = within (λ n → ∼-cong Q.≈-refl (Q.+-cong ε≈δ Q.≈-refl) Q.≈-refl (h n))

-- The triangle inequality: compare x n and z n through x m, y m and z m,
-- for an arbitrary m, and let m grow.
≈-trans : ∀ {x y z ε δ} → x ≈[ ε ] y → y ≈[ δ ] z → x ≈[ ε +q δ ] z
≈-trans {x} {y} {z} {ε} {δ} (within h₁) (within h₂) = within (λ n → ∼-by-1/suc 5 (bound n))
  where
    bound : ∀ n m → seq x n ∼[ (ε +q δ +q (1/suc n +q 1/suc n)) +q ↑ (⁺ 6) *q 1/suc m ] seq z n
    bound n m = ∼-cong Q.≈-refl eq Q.≈-refl
      (∼-trans (∼-trans (∼-trans (reg∼ x n m) (h₁ m)) (h₂ m)) (reg∼ z m n))
      where
        a b : ℚ
        a = 1/suc n
        b = 1/suc m
        eq : (((a +q b) +q (ε +q (b +q b))) +q (δ +q (b +q b))) +q (b +q a)
             ≈q (ε +q δ +q (a +q a)) +q ↑ (⁺ 6) *q b
        eq = solveℚ #4 (λ a b ε δ → (((a ⊕ b) ⊕ (ε ⊕ (b ⊕ b))) ⊕ (δ ⊕ (b ⊕ b))) ⊕ (b ⊕ a)
                                    ≐ (ε ⊕ δ ⊕ (a ⊕ a)) ⊕ κ (⁺ 6) ⊛ b) Q.≈-refl a b ε δ

-- Equal reals are at distance 0; reals at distance ≤ 1/(k+1) for every k
-- are equal.
≃⇒≈ : ∀ {x y} → x ≃ y → x ≈[ 0ℚ ] y
≃⇒≈ x≃y = within (λ n → ∼-cong Q.≈-refl (Q.≈-sym (Q.+-identityˡ _)) Q.≈-refl (≃⇒∼ x≃y n))

≈⇒≃ : ∀ {x y} → (∀ k → x ≈[ 1/suc k ] y) → x ≃ y
≈⇒≃ {x} {y} h = ≃ʳ (λ n → ∼⇒∣-∣≤ (∼-by-1/suc 0 (λ j →
  ∼-cong Q.≈-refl (eq n j) Q.≈-refl (near-bound (h j) n))))
  where
    eq : ∀ n j → 1/suc j +q (1/suc n +q 1/suc n) ≈q (1/suc n +q 1/suc n) +q ↑ (⁺ 1) *q 1/suc j
    eq n j = solveℚ #2 (λ a e → e ⊕ (a ⊕ a) ≐ (a ⊕ a) ⊕ κ (⁺ 1) ⊛ e) Q.≈-refl (1/suc n) (1/suc j)

-- Distance bounds respect equality.
≈-respˡ-≃ : ∀ {x x′ y ε} → x ≃ x′ → x ≈[ ε ] y → x′ ≈[ ε ] y
≈-respˡ-≃ x≃x′ h = ≈-cong-ε (Q.+-identityˡ _) (≈-trans (≃⇒≈ (≃-sym x≃x′)) h)

≈-respʳ-≃ : ∀ {x y y′ ε} → y ≃ y′ → x ≈[ ε ] y → x ≈[ ε ] y′
≈-respʳ-≃ y≃y′ h = ≈-cong-ε (Q.+-identityʳ _) (≈-trans h (≃⇒≈ y≃y′))

-- A criterion: it suffices to bound the terms from some index N on, with
-- an extra error 4/(p+1) that vanishes as p grows.
eventually⇒≈ : ∀ {x y ε} N → (∀ p → N N.≤ p → seq x p ∼[ ε +q ↑ (⁺ 4) *q 1/suc p ] seq y p) → x ≈[ ε ] y
eventually⇒≈ {x} {y} {ε} N h = within (λ n → ∼-by-1/suc 5 (bound n))
  where
    bound : ∀ n j → seq x n ∼[ (ε +q (1/suc n +q 1/suc n)) +q ↑ (⁺ 6) *q 1/suc j ] seq y n
    bound n j = ∼-weaken le (∼-trans (∼-trans (reg∼ x n p) (h p (≤+ʳ j N))) (reg∼ y p n))
      where
        p : ℕ
        p = j N.+ N
        a b c : ℚ
        a = 1/suc n
        b = 1/suc p
        c = 1/suc j
        le : ((a +q b) +q (ε +q ↑ (⁺ 4) *q b)) +q (b +q a) ≤q (ε +q (a +q a)) +q ↑ (⁺ 6) *q c
        le = ≤-rearrange (scale-≤ 5 (1/suc-anti (N.m≤m+n j N)))
          (solveℚ #4 (λ a b c ε → (((a ⊕ b) ⊕ (ε ⊕ κ (⁺ 4) ⊛ b)) ⊕ (b ⊕ a)) ⊕ κ (⁺ 6) ⊛ c
                                  ≐ ((ε ⊕ (a ⊕ a)) ⊕ κ (⁺ 6) ⊛ c) ⊕ κ (⁺ 6) ⊛ b) Q.≈-refl a b c ε)

------------------------------------------------------------------------
-- 1.1 Equivalence with the order-based formulation

≈⇒≈ᵒ : ∀ {x y ε} → x ≈[ ε ] y → x ≈ᵒ[ ε ] y
≈⇒≈ᵒ {x} {y} {ε} (within h) = ≤ʳ (nonneg lower-bound) , ≤ʳ (nonneg upper-bound)
  where
    -- the errors 2/(4n+4) at the index M = odd (odd n) where x − y is sampled
    le : ∀ n → 1/suc (odd (odd n)) +q 1/suc (odd (odd n)) ≤q 1/suc n
    le n = Q.≤-resp-≈ (Q.≈-sym (1/suc-odd (odd n))) Q.≈-refl (1/suc-odd-≤ n)
    upper-bound : ∀ n → -q (1/suc n) ≤q ε +q -q (seq x (odd (odd n)) +q -q seq y (odd (odd n)))
    upper-bound n = ≤-rearrange (Q.+-mono-≤ (upper (h (odd (odd n)))) (le n))
      (solveℚ #5 (λ xM yM ε eM en → (⊝ en) ⊕ ((yM ⊕ (ε ⊕ (eM ⊕ eM))) ⊕ en)
                                   ≐ (ε ⊕ ⊝ (xM ⊕ ⊝ yM)) ⊕ (xM ⊕ (eM ⊕ eM)))
              Q.≈-refl (seq x (odd (odd n))) (seq y (odd (odd n))) ε (1/suc (odd (odd n))) (1/suc n))
    lower-bound : ∀ n → -q (1/suc n) ≤q (seq x (odd (odd n)) +q -q seq y (odd (odd n))) +q -q (-q ε)
    lower-bound n = ≤-rearrange (Q.+-mono-≤ (lower (h (odd (odd n)))) (le n))
      (solveℚ #5 (λ xM yM ε eM en → (⊝ en) ⊕ ((xM ⊕ (ε ⊕ (eM ⊕ eM))) ⊕ en)
                                   ≐ ((xM ⊕ ⊝ yM) ⊕ ⊝ (⊝ ε)) ⊕ (yM ⊕ (eM ⊕ eM)))
              Q.≈-refl (seq x (odd (odd n))) (seq y (odd (odd n))) ε (1/suc (odd (odd n))) (1/suc n))

≈ᵒ⇒≈ : ∀ {x y ε} → x ≈ᵒ[ ε ] y → x ≈[ ε ] y
≈ᵒ⇒≈ {x} {y} {ε} (≤ʳ (nonneg hl) , ≤ʳ (nonneg hu)) =
  within (λ n → close (≤-by-1/suc 2 (U n)) (≤-by-1/suc 2 (L n)))
  where
    M : ℕ → ℕ
    M j = odd (odd j)
    eM≤ej : ∀ j → 1/suc (M j) ≤q 1/suc j
    eM≤ej j = 1/suc-anti (N.≤-trans (odd-≥ j) (odd-≥ (odd j)))
    U : ∀ n j → seq x n ≤q (seq y n +q (ε +q (1/suc n +q 1/suc n))) +q ↑ (⁺ 3) *q 1/suc j
    U n j = ≤-rearrange
      (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ (upper (reg∼ x n (M j))) (≥-‿⇒0≤+ (hu j)))
                                          (upper (reg∼ y (M j) n))) (eM≤ej j)) (eM≤ej j))
      (solveℚ #8 (λ xn xM yM yn ε en eM ej →
                    xn ⊕ (((((xM ⊕ (en ⊕ eM)) ⊕ ((ε ⊕ ⊝ (xM ⊕ ⊝ yM)) ⊕ ej)) ⊕ (yn ⊕ (eM ⊕ en))) ⊕ ej) ⊕ ej)
                    ≐ ((yn ⊕ (ε ⊕ (en ⊕ en))) ⊕ κ (⁺ 3) ⊛ ej) ⊕ ((((xn ⊕ κ 0ℤ) ⊕ yM) ⊕ eM) ⊕ eM))
              Q.≈-refl (seq x n) (seq x (M j)) (seq y (M j)) (seq y n) ε (1/suc n) (1/suc (M j)) (1/suc j))
    L : ∀ n j → seq y n ≤q (seq x n +q (ε +q (1/suc n +q 1/suc n))) +q ↑ (⁺ 3) *q 1/suc j
    L n j = ≤-rearrange
      (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ (upper (reg∼ y n (M j))) (≥-‿⇒0≤+ (hl j)))
                                          (upper (reg∼ x (M j) n))) (eM≤ej j)) (eM≤ej j))
      (solveℚ #8 (λ xn xM yM yn ε en eM ej →
                    yn ⊕ (((((yM ⊕ (en ⊕ eM)) ⊕ (((xM ⊕ ⊝ yM) ⊕ ⊝ (⊝ ε)) ⊕ ej)) ⊕ (xn ⊕ (eM ⊕ en))) ⊕ ej) ⊕ ej)
                    ≐ ((xn ⊕ (ε ⊕ (en ⊕ en))) ⊕ κ (⁺ 3) ⊛ ej) ⊕ ((((yn ⊕ κ 0ℤ) ⊕ xM) ⊕ eM) ⊕ eM))
              Q.≈-refl (seq x n) (seq x (M j)) (seq y (M j)) (seq y n) ε (1/suc n) (1/suc (M j)) (1/suc j))

------------------------------------------------------------------------
-- 2. The sequence is its own limit
--
-- Bishop's estimate  ∣ x − x n ∣ ≤ 1/(n+1).  A real number is within
-- 1/(n+1) of (the embedding of) its own n-th approximation; this is what
-- "the regular sequence x converges to the real number x" means.

approximation : ∀ x n → x ≈[ 1/suc n ] ι (seq x n)
approximation x n = within (λ m → ∼-weaken (le m) (reg∼ x m n))
  where
    le : ∀ m → 1/suc m +q 1/suc n ≤q 1/suc n +q (1/suc m +q 1/suc m)
    le m = ≤-rearrange (1/suc-nonneg m)
      (solveℚ #2 (λ a b → (a ⊕ b) ⊕ a ≐ (b ⊕ (a ⊕ a)) ⊕ κ 0ℤ) Q.≈-refl (1/suc m) (1/suc n))

-- The same, stated with the order:  − 1/(n+1) ≤ x − x n ≤ 1/(n+1).
approximationᵒ : ∀ x n → x ≈ᵒ[ 1/suc n ] ι (seq x n)
approximationᵒ x n = ≈⇒≈ᵒ (approximation x n)

------------------------------------------------------------------------
-- 3. Density of ℚ and the Archimedean property

-- Between two reals there is a rational.  If x < y, the difference y − x
-- is eventually above some margin c > 0; we choose e = 1/(j+1) with
-- 6e < c and a good approximation x P, and take q = x P + 3e.
density : ∀ {x y} → x < y → Σ[ q ∈ ℚ ] (x < ι q × ι q < y)
density {x} {y} (<ʳ d) =
  q , <ʳ (PosBound⇒Pos (posBound e (1/suc-pos j) j above-x))
    , <ʳ (PosBound⇒Pos (posBound e (1/suc-pos j) j below-y))
  where
    B : PosBound (y - x)
    B = Pos⇒PosBound d
    c : ℚ
    c = margin B
    j : ℕ
    j = proj₁ (1/suc-small 5 (margin-pos B))
    e : ℚ
    e = 1/suc j
    small : ↑ (⁺ 6) *q e <q c
    small = proj₂ (1/suc-small 5 (margin-pos B))
    six : ((((e +q e) +q e) +q e) +q e) +q e ≤q c
    six = Q.≤-resp-≈ (solveℚ #1 (λ e → κ (⁺ 6) ⊛ e ≐ ((((e ⊕ e) ⊕ e) ⊕ e) ⊕ e) ⊕ e) Q.≈-refl e) Q.≈-refl
                     (Q.<⇒≤ small)
    n P : ℕ
    n = j N.+ start B
    P = odd n
    eP≤e : 1/suc P ≤q e
    eP≤e = 1/suc-anti (N.≤-trans (N.m≤m+n j (start B)) (odd-≥ n))
    gap : c ≤q seq y P +q -q seq x P
    gap = ≥margin B n (≤+ʳ j (start B))
    q : ℚ
    q = seq x P +q ((e +q e) +q e)
    eI≤e : ∀ i → j N.≤ i → 1/suc (odd i) ≤q e
    eI≤e i j≤i = 1/suc-anti (N.≤-trans j≤i (odd-≥ i))
    above-x : ∀ i → j N.≤ i → e ≤q q +q -q seq x (odd i)
    above-x i j≤i = move (≤-rearrange
      (Q.+-mono-≤ (Q.+-mono-≤ (upper (reg∼ x (odd i) P)) (eI≤e i j≤i)) eP≤e)
      (solveℚ #5 (λ e xI xP eI eP → (e ⊕ xI) ⊕ (((xP ⊕ (eI ⊕ eP)) ⊕ e) ⊕ e)
                                   ≐ (xP ⊕ ((e ⊕ e) ⊕ e)) ⊕ ((xI ⊕ eI) ⊕ eP))
              Q.≈-refl e (seq x (odd i)) (seq x P) (1/suc (odd i)) (1/suc P)))
    below-y : ∀ i → j N.≤ i → e ≤q seq y (odd i) +q -q q
    below-y i j≤i = move (≤-rearrange
      (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ (Q.+-mono-≤ gap (upper (reg∼ y P (odd i)))) eP≤e) (eI≤e i j≤i)) six)
      (solveℚ #7 (λ e xP yP yI eP eI c →
                    (e ⊕ (xP ⊕ ((e ⊕ e) ⊕ e))) ⊕ (((((yP ⊕ ⊝ xP) ⊕ (yI ⊕ (eP ⊕ eI))) ⊕ e) ⊕ e) ⊕ c)
                    ≐ yI ⊕ ((((c ⊕ yP) ⊕ eP) ⊕ eI) ⊕ ((((((e ⊕ e) ⊕ e) ⊕ e) ⊕ e) ⊕ e))))
              Q.≈-refl e (seq x P) (seq y P) (seq y (odd i)) (1/suc P) (1/suc (odd i)) c))

-- Every real is below some natural number: x i ≤ x 0 + 2 for all i, so
-- any n above x 0 + 3 will do.
archimedean : ∀ x → ∃[ n ] (x < ι (↑ (⁺ n)))
archimedean x = n , <ʳ (PosBound⇒Pos (posBound e₀ (1/suc-pos zero) zero bnd))
  where
    e₀ : ℚ
    e₀ = 1/suc zero
    q : ℚ
    q = seq x zero +q ((e₀ +q e₀) +q e₀)
    n : ℕ
    n = proj₁ (Q.archimedean q)
    q<n : q <q ↑ (⁺ n)
    q<n = proj₂ (Q.archimedean q)
    bnd : ∀ i → zero N.≤ i → e₀ ≤q ↑ (⁺ n) +q -q seq x (odd i)
    bnd i _ = move (≤-rearrange
      (Q.+-mono-≤ (Q.+-mono-≤ (upper (reg∼ x (odd i) zero)) (1/suc-anti N.z≤n)) (Q.<⇒≤ q<n))
      (solveℚ #5 (λ e₀ xI x₀ eI m → (e₀ ⊕ xI) ⊕ (((x₀ ⊕ (eI ⊕ e₀)) ⊕ e₀) ⊕ m)
                                    ≐ m ⊕ ((xI ⊕ eI) ⊕ (x₀ ⊕ ((e₀ ⊕ e₀) ⊕ e₀))))
              Q.≈-refl e₀ (seq x (odd i)) (seq x zero) (1/suc (odd i)) (↑ (⁺ n))))

------------------------------------------------------------------------
-- 4. Cauchy sequences and convergence

-- A sequence of reals converges to ℓ when, for every precision 1/(k+1),
-- its terms are eventually that close to ℓ.
ConvergesTo : (ℕ → ℝ) → ℝ → Set
ConvergesTo a ℓ = ∀ k → ∃[ N ] (∀ n → N N.≤ n → a n ≈[ 1/suc k ] ℓ)

-- The same, with the order-based distance.
ConvergesToᵒ : (ℕ → ℝ) → ℝ → Set
ConvergesToᵒ a ℓ = ∀ k → ∃[ N ] (∀ n → N N.≤ n → a n ≈ᵒ[ 1/suc k ] ℓ)

ConvergesTo⇒ᵒ : ∀ {a ℓ} → ConvergesTo a ℓ → ConvergesToᵒ a ℓ
ConvergesTo⇒ᵒ h k = proj₁ (h k) , λ n N≤n → ≈⇒≈ᵒ (proj₂ (h k) n N≤n)

ConvergesToᵒ⇒ : ∀ {a ℓ} → ConvergesToᵒ a ℓ → ConvergesTo a ℓ
ConvergesToᵒ⇒ h k = proj₁ (h k) , λ n N≤n → ≈ᵒ⇒≈ (proj₂ (h k) n N≤n)

-- A Cauchy sequence comes with a modulus: from index modulus k on, any
-- two terms are within 1/(k+1).
record CauchySeq : Set where
  field
    term    : ℕ → ℝ
    modulus : ℕ → ℕ
    cauchy  : ∀ k m n → modulus k N.≤ m → modulus k N.≤ n → term m ≈[ 1/suc k ] term n
open CauchySeq public

-- Convergent sequences are Cauchy.
convergent⇒cauchy : ∀ {a ℓ} → ConvergesTo a ℓ → CauchySeq
convergent⇒cauchy {a} {ℓ} h = record
  { term = a
  ; modulus = λ k → proj₁ (h (odd k))
  ; cauchy = λ k m n N≤m N≤n →
      ≈-cong-ε (1/suc-odd k) (≈-trans (proj₂ (h (odd k)) m N≤m) (≈-sym (proj₂ (h (odd k)) n N≤n)))
  }

-- The rational approximations of a real form a Cauchy sequence converging
-- to it.
approximations : ℝ → CauchySeq
approximations x = record
  { term = λ n → ι (seq x n)
  ; modulus = odd
  ; cauchy = λ k m n k≤m k≤n →
      ≈-weaken (Q.≤-resp-≈ Q.≈-refl (1/suc-odd k) (Q.+-mono-≤ (1/suc-anti k≤m) (1/suc-anti k≤n)))
               (≈-trans (≈-sym (approximation x m)) (approximation x n))
  }

approximations-converge : ∀ x → ConvergesTo (λ n → ι (seq x n)) x
approximations-converge x k = k , λ n k≤n → ≈-weaken (1/suc-anti k≤n) (≈-sym (approximation x n))

------------------------------------------------------------------------
-- 5. Completeness
--
-- The limit is built by a diagonal argument.  Let idx be a non-decreasing
-- sequence of indices with idx n ≥ modulus (2n+1), so that the reals
-- a n = term (idx n) satisfy  a m ≈[ 1/(2m+2) ] a n  for m ≤ n.  The limit
-- is the sequence of rationals
--
--     ℓ n = (a n) (2n+1),
--
-- the (2n+1)-th approximation of the n-th selected term.  Both errors are
-- then at most 1/(2n+2), which makes ℓ regular.

module Limit (s : CauchySeq) where

  -- idx n = modulus 1 + modulus 3 + ⋯ + modulus (2n+1): a sum rather
  -- than a maximum, which is just as good and needs no case analysis.
  idx : ℕ → ℕ
  idx zero    = modulus s (odd zero)
  idx (suc n) = idx n N.+ modulus s (odd (suc n))

  idx-≥ : ∀ n → modulus s (odd n) N.≤ idx n
  idx-≥ zero    = N.≤-refl
  idx-≥ (suc n) = ≤+ʳ (idx n) (modulus s (odd (suc n)))

  private
    idx-step : ∀ m k → idx m N.≤ idx (m N.+ k)
    idx-step m zero    = ≡.subst (λ t → idx m N.≤ idx t) (≡.sym (N.+-identityʳ m)) N.≤-refl
    idx-step m (suc k) = N.≤-trans (idx-step m k)
      (≡.subst (λ t → idx (m N.+ k) N.≤ idx t) (≡.sym (N.+-suc m k))
               (N.m≤m+n (idx (m N.+ k)) (modulus s (odd (suc (m N.+ k))))))

  idx-mono : ∀ {m n} → m N.≤ n → idx m N.≤ idx n
  idx-mono {m} (k , refl) = idx-step m k

  -- The selected terms.
  stage : ℕ → ℝ
  stage n = term s (idx n)

  stage-cauchy : ∀ {m n} → m N.≤ n → stage m ≈[ 1/suc (odd m) ] stage n
  stage-cauchy {m} {n} m≤n =
    cauchy s (odd m) (idx m) (idx n) (idx-≥ m) (N.≤-trans (idx-≥ m) (idx-mono m≤n))

  private
    -- regularity of the diagonal, for m ≤ n
    reg-≤ : ∀ {m n} → m N.≤ n →
            seq (stage m) (odd m) ∼[ 1/suc m +q 1/suc n ] seq (stage n) (odd n)
    reg-≤ {m} {n} m≤n = ∼-by-1/suc 3 (λ p → ∼-weaken (le p)
      (∼-trans (∼-trans (reg∼ (stage m) (odd m) p) (near-bound (stage-cauchy m≤n) p))
               (reg∼ (stage n) p (odd n))))
      where
        le : ∀ p → ((1/suc (odd m) +q 1/suc p) +q (1/suc (odd m) +q (1/suc p +q 1/suc p)))
                     +q (1/suc p +q 1/suc (odd n))
                   ≤q (1/suc m +q 1/suc n) +q ↑ (⁺ 4) *q 1/suc p
        le p = ≤-rearrange (1/suc-odd-≤ n) (Q.≈-trans
          (solveℚ #4 (λ a b c d → (((a ⊕ b) ⊕ (a ⊕ (b ⊕ b))) ⊕ (b ⊕ c)) ⊕ d
                                  ≐ (((a ⊕ a) ⊕ d) ⊕ κ (⁺ 4) ⊛ b) ⊕ c)
                  Q.≈-refl (1/suc (odd m)) (1/suc p) (1/suc (odd n)) (1/suc n))
          (Q.+-cong (Q.+-cong (Q.+-cong (1/suc-odd m) (Q.≈-refl {1/suc n})) (Q.≈-refl {↑ (⁺ 4) *q 1/suc p}))
                    (Q.≈-refl {1/suc (odd n)})))

    lim-reg : ∀ m n → m N.≤ n ⊎ n N.≤ m →
              ∣ seq (stage m) (odd m) -q seq (stage n) (odd n) ∣ ≤q 1/suc m +q 1/suc n
    lim-reg m n (inj₁ m≤n) = ∼⇒∣-∣≤ (reg-≤ m≤n)
    lim-reg m n (inj₂ n≤m) = ∼⇒∣-∣≤ (∼-cong Q.≈-refl (Q.+-comm (1/suc n) (1/suc m)) Q.≈-refl (∼-sym (reg-≤ n≤m)))

  -- The limit.
  lim : ℝ
  seq lim n   = seq (stage n) (odd n)
  reg lim m n = lim-reg m n (N.≤-total m n)

  -- Each selected term is close to the limit ...
  stage-limit : ∀ q → stage q ≈[ 1/suc (odd q) ] lim
  stage-limit q = eventually⇒≈ q (λ p q≤p → ∼-weaken (le p)
    (∼-trans (near-bound (stage-cauchy q≤p) p) (reg∼ (stage p) p (odd p))))
    where
      le : ∀ p → (1/suc (odd q) +q (1/suc p +q 1/suc p)) +q (1/suc p +q 1/suc (odd p))
                 ≤q 1/suc (odd q) +q ↑ (⁺ 4) *q 1/suc p
      le p = ≤-rearrange (1/suc-odd-≤ p)
        (solveℚ #3 (λ e b c → ((e ⊕ (b ⊕ b)) ⊕ (b ⊕ c)) ⊕ b ≐ (e ⊕ κ (⁺ 4) ⊛ b) ⊕ c)
                Q.≈-refl (1/suc (odd q)) (1/suc p) (1/suc (odd p)))

  -- ... and so is every term from index idx k on.
  lim-converges : ConvergesTo (term s) lim
  lim-converges k = idx k , λ n idx≤n → ≈-cong-ε (1/suc-odd k)
    (≈-trans (cauchy s (odd k) n (idx k) (N.≤-trans (idx-≥ k) idx≤n) (idx-≥ k)) (stage-limit k))

-- THE COMPLETENESS THEOREM: every Cauchy sequence of reals converges.
completeness : (s : CauchySeq) → Σ[ ℓ ∈ ℝ ] ConvergesTo (term s) ℓ
completeness s = Limit.lim s , Limit.lim-converges s

-- Limits are unique (up to equality of reals) ...
limit-unique : ∀ {a ℓ ℓ′} → ConvergesTo a ℓ → ConvergesTo a ℓ′ → ℓ ≃ ℓ′
limit-unique {a} {ℓ} {ℓ′} h h′ = ≈⇒≃ bound
  where
    bound : ∀ k → ℓ ≈[ 1/suc k ] ℓ′
    bound k = ≈-cong-ε (1/suc-odd k) (≈-trans (≈-sym (proj₂ (h (odd k)) n (N.m≤m+n N N′)))
                                              (proj₂ (h′ (odd k)) n (≤+ʳ N N′)))
      where
        N N′ n : ℕ
        N  = proj₁ (h (odd k))
        N′ = proj₁ (h′ (odd k))
        n  = N N.+ N′

-- ... and may be replaced by equal reals.
limit-resp-≃ : ∀ {a ℓ ℓ′} → ℓ ≃ ℓ′ → ConvergesTo a ℓ → ConvergesTo a ℓ′
limit-resp-≃ ℓ≃ℓ′ h k = proj₁ (h k) , λ n N≤n → ≈-respʳ-≃ ℓ≃ℓ′ (proj₂ (h k) n N≤n)
