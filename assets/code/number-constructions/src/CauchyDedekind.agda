------------------------------------------------------------------------
-- Cauchy reals and Dedekind reals
--
-- Two constructions of the real numbers live in this development:
--
--   * CauchyReals: Bishop's regular sequences of rationals, x : ℕ → ℚ
--     with  ∣ x m − x n ∣ ≤ 1/(m+1) + 1/(n+1)  (constructive, --safe);
--   * Ch5Reals: Dedekind cuts, given by their lower parts L ⊆ ℚ
--     (classical: Chapter 5 uses the law of excluded middle).
--
-- This module compares them.  From a Cauchy real x we build its cut,
-- the set of rationals that lie strictly below one of the intervals
-- [x n − 1/(n+1), x n + 1/(n+1)] that contain x.  Conversely, from a
-- cut c we pick, for each n, a rational aₙ ∈ c with aₙ + 1/(n+1) ∉ c;
-- the sequence (aₙ) is regular.  The two maps are inverse to each
-- other (up to the equalities of the two constructions), and the map
-- from Cauchy reals to cuts preserves and reflects the order and
-- preserves the embedding of ℚ and addition.
--
-- The moral.  The direction Cauchy → Dedekind is *constructive*: the
-- definitions and proofs of sections 1–4 below use no excluded middle
-- (only Chapter 5's definitions of cuts, of their order and of their
-- sum are used, and they are constructive).  The single exception is
-- toCut-neg, which borrows Chapter 5's law x + (−x) = 0 for cuts, a law
-- proved there with excluded middle.  A cut is a predicate, and
-- the predicate "p is below some approximation of x" can be written
-- down without deciding anything.
--
-- The direction Dedekind → Cauchy (section 5) has to *produce*, for
-- every n, a rational approximation aₙ of the cut.  A cut only tells us
-- which rationals are in it, not how to find one near its boundary.
-- Here the rationals are chosen with Chapter 5's `approx`, which finds
-- the least k such that a₀ + k·w ∉ c and so decides membership in c by
-- excluded middle.  In constructive mathematics without countable
-- choice this step is not available, and indeed the Cauchy reals and
-- the Dedekind reals can then be different (the Cauchy reals are, in
-- general, only a part of the Dedekind reals).  With excluded middle
-- (or just countable choice) they are isomorphic.
--
-- Contents:
--   1. The cut of a Cauchy real
--   2. Membership and the order of Cauchy reals
--   3. The cut map preserves and reflects order and equality; rationals
--   4. The cut map preserves addition and negation
--   5. From cuts to Cauchy sequences (classical)
--   6. The two constructions are isomorphic
------------------------------------------------------------------------

{-# OPTIONS --lossy-unification #-}

module CauchyDedekind where

open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (AbelianGroup)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
import Ch3Integers as Z
open Z using (⁺_; 0ℤ)
import Ch4Rationals as Q
open Q using (ℚ; 0ℚ; 1ℚ; ↑_)
  renaming (_≈_ to _≈q_; _≤_ to _≤q_; _<_ to _<q_;
            _+_ to _+q_; _*_ to _*q_; -_ to -q_; _-_ to _-q_)
open Q.ℚ-Solver using () renaming
  (solve to solveℚ; _:+_ to _⊕_; _:*_ to _⊛_; :-_ to ⊝_; _:=_ to _≐_; con to κ)

import CauchyReals as C
open C using (seq; reg; 1/suc_; 1/suc-pos; 1/suc-nonneg; 1/suc-anti; 1/suc-small; 1/suc-<;
              odd; odd-≥; 1/suc-odd; reg∼; close; upper; lower;
              ≤-rearrange; <-rearrange; +-mono-<-≤; <⇒0<+-)
import Ch5Reals as D

------------------------------------------------------------------------
-- Rational rearrangements used below.

private
  from- : ∀ {p a b} → p <q a -q b → p <q a +q (-q b)
  from- {p} {a} {b} = Q.<-resp-≈ Q.≈-refl (Q.-‿def a b)

  to- : ∀ {p a b} → p <q a +q (-q b) → p <q a -q b
  to- {p} {a} {b} = Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.-‿def a b))

  -- a + e < b  ⇒  a < b − e
  shift : ∀ {a b e} → a +q e <q b → a <q b -q e
  shift {a} {b} {e} h = to- (<-rearrange h (solveℚ #3 (λ a b e → a ⊕ b ≐ (b ⊕ ⊝ e) ⊕ (a ⊕ e)) Q.≈-refl a b e))

  -- a − e ≤ b  ⇒  a ≤ b + e
  unshift-≤ : ∀ {a b e} → a -q e ≤q b → a ≤q b +q e
  unshift-≤ {a} {b} {e} h = ≤-rearrange (Q.≤-resp-≈ (Q.-‿def a e) Q.≈-refl h)
    (solveℚ #3 (λ a b e → a ⊕ b ≐ (b ⊕ e) ⊕ (a ⊕ ⊝ e)) Q.≈-refl a b e)

  -- Strict bounds can be widened by a non-negative amount.
  widenˡ : ∀ {a b e f} → a <q b +q e → 0ℚ ≤q f → a ≤q b +q (f +q e)
  widenˡ {a} {b} {e} {f} lt 0≤f = ≤-rearrange (Q.+-mono-≤ (Q.<⇒≤ lt) 0≤f)
    (solveℚ #4 (λ a b e f → a ⊕ ((b ⊕ e) ⊕ f) ≐ (b ⊕ (f ⊕ e)) ⊕ (a ⊕ κ 0ℤ)) Q.≈-refl a b e f)

  widenʳ : ∀ {a b e f} → a <q b +q e → 0ℚ ≤q f → a ≤q b +q (e +q f)
  widenʳ {a} {b} {e} {f} lt 0≤f = ≤-rearrange (Q.+-mono-≤ (Q.<⇒≤ lt) 0≤f)
    (solveℚ #4 (λ a b e f → a ⊕ ((b ⊕ e) ⊕ f) ≐ (b ⊕ (e ⊕ f)) ⊕ (a ⊕ κ 0ℤ)) Q.≈-refl a b e f)

  -- If p < A + B, then p < a + b for some a < A and b < B.
  split : ∀ {p A B} → p <q A +q B → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (a <q A × b <q B × p <q a +q b)
  split {p} {A} {B} lt = a , b , proj₂ (Q.density h₁) , proj₂ (Q.density h₂) , p<a+b
    where
      h₁ : p +q (-q B) <q A
      h₁ = <-rearrange lt (solveℚ #3 (λ p A B → (p ⊕ ⊝ B) ⊕ (A ⊕ B) ≐ A ⊕ p) Q.≈-refl p A B)
      a : ℚ
      a = Q.mid (p +q (-q B)) A
      h₂ : p +q (-q a) <q B
      h₂ = <-rearrange (proj₁ (Q.density h₁))
             (solveℚ #3 (λ p a B → (p ⊕ ⊝ a) ⊕ a ≐ B ⊕ (p ⊕ ⊝ B)) Q.≈-refl p a B)
      b : ℚ
      b = Q.mid (p +q (-q a)) B
      p<a+b : p <q a +q b
      p<a+b = <-rearrange (proj₁ (Q.density h₂))
                (solveℚ #3 (λ p a b → p ⊕ b ≐ (a ⊕ b) ⊕ (p ⊕ ⊝ a)) Q.≈-refl p a b)

------------------------------------------------------------------------
-- 1. The cut of a Cauchy real
------------------------------------------------------------------------

-- The n-th term of a Cauchy real x locates it in the interval
-- [x n − 1/(n+1), x n + 1/(n+1)].  A rational p is below x when it is
-- below the left end of one of these intervals.
record Below (x : C.ℝ) (p : ℚ) : Set where
  constructor below
  field
    index : ℕ
    under : p <q seq x index -q 1/suc index
open Below public

-- No rational above the right end of an interval is below x.
above-∉ : ∀ x m → ¬ Below x (seq x m +q 1/suc m)
above-∉ x m (below n lt) = Q.<-irrefl (<-rearrange {c = 0ℚ} {d = 0ℚ}
  (+-mono-<-≤ (from- lt) (upper (reg∼ x n m)))
  (solveℚ #4 (λ xm xn em en → κ 0ℤ ⊕ ((xn ⊕ ⊝ en) ⊕ (xm ⊕ (en ⊕ em))) ≐ κ 0ℤ ⊕ ((xm ⊕ em) ⊕ xn))
          Q.≈-refl (seq x m) (seq x n) (1/suc m) (1/suc n)))

-- The cut of a Cauchy real.  All six properties are proved
-- constructively: no excluded middle is used.
toCut : C.ℝ → D.ℝ
toCut x = record
  { L         = Below x
  ; L-resp    = λ { p≈q (below n lt) → below n (Q.<-resp-≈ p≈q Q.≈-refl lt) }
  ; inhabited = (seq x zero -q 1/suc zero) -q 1ℚ , below zero (Q.below (seq x zero -q 1/suc zero))
  ; bounded   = seq x zero +q 1/suc zero , above-∉ x zero
  ; down      = λ { (below n lt) p<q → below n (Q.<-trans p<q lt) }
  ; rounded   = λ { {p} (below n lt) →
                    Q.mid p (seq x n -q 1/suc n) , proj₁ (Q.density lt) , below n (proj₂ (Q.density lt)) }
  }

------------------------------------------------------------------------
-- 2. Membership and the order of Cauchy reals
--
-- p is in the cut of x exactly when ι p < x in the (constructive) order
-- of the Cauchy reals.  Everything else in sections 3 and 4 is reduced
-- to this fact.

∈⇒ι< : ∀ {x p} → Below x p → C.ι p C.< x
∈⇒ι< {x} {p} (below n lt) = C.<ʳ (C.pos k (<-rearrange
    (+-mono-<-≤ (+-mono-<-≤ small (upper (reg∼ x n o))) (1/suc-anti (odd-≥ k)))
    (solveℚ #6 (λ xn xo p en eo ek → ek ⊕ ((((xn ⊕ ⊝ en) ⊕ ⊝ p) ⊕ (xo ⊕ (en ⊕ eo))) ⊕ ek)
                                    ≐ (xo ⊕ ⊝ p) ⊕ ((κ (⁺ 2) ⊛ ek ⊕ xn) ⊕ eo))
            Q.≈-refl (seq x n) (seq x o) p (1/suc n) (1/suc o) (1/suc k))))
  where
    0<δ : 0ℚ <q (seq x n +q (-q (1/suc n))) +q (-q p)
    0<δ = <⇒0<+- (from- lt)
    k o : ℕ
    k = proj₁ (1/suc-small 1 0<δ)
    o = odd k
    small : ↑ (⁺ 2) *q 1/suc k <q (seq x n +q (-q (1/suc n))) +q (-q p)
    small = proj₂ (1/suc-small 1 0<δ)

ι<⇒∈ : ∀ {x p} → C.ι p C.< x → Below x p
ι<⇒∈ {x} {p} (C.<ʳ (C.pos k above)) = below (odd k) (to- (<-rearrange
    (+-mono-<-≤ above (1/suc-anti (odd-≥ k)))
    (solveℚ #4 (λ p xo ek eo → p ⊕ ((xo ⊕ ⊝ p) ⊕ ek) ≐ (xo ⊕ ⊝ eo) ⊕ (ek ⊕ eo))
            Q.≈-refl p (seq x (odd k)) (1/suc k) (1/suc (odd k)))))

-- A rational outside the cut of x is an upper bound of x.
∉⇒≤ι : ∀ {x q} → ¬ Below x q → x C.≤ C.ι q
∉⇒≤ι {x} {q} q∉x = C.≤ʳ (C.nonneg λ n → Q.≮⇒≥ λ lt → q∉x (below (odd n) (to- (<-rearrange
    (+-mono-<-≤ lt (1/suc-anti (odd-≥ n)))
    (solveℚ #4 (λ q xo en eo → q ⊕ ((⊝ en) ⊕ en) ≐ (xo ⊕ ⊝ eo) ⊕ ((q ⊕ ⊝ xo) ⊕ eo))
            Q.≈-refl q (seq x (odd n)) (1/suc n) (1/suc (odd n)))))))

------------------------------------------------------------------------
-- 3. Order, equality and rationals
------------------------------------------------------------------------

toCut-mono-≤ : ∀ {x y} → x C.≤ y → toCut x D.≤ toCut y
toCut-mono-≤ x≤y = D.≤ʳ (λ p∈x → ι<⇒∈ (C.<-≤-trans (∈⇒ι< p∈x) x≤y))

toCut-cong : ∀ {x y} → x C.≃ y → toCut x D.≃ toCut y
toCut-cong x≃y = D.≃ʳ (toCut-mono-≤ (C.≤-reflexive x≃y)) (toCut-mono-≤ (C.≤-reflexive (C.≃-sym x≃y)))

-- If x < y, the right end of a fine enough interval around x separates
-- the two cuts.
toCut-mono-< : ∀ {x y} → x C.< y → toCut x D.< toCut y
toCut-mono-< {x} {y} (C.<ʳ (C.pos k above)) =
  D.<ʳ (seq x o +q 1/suc o) (above-∉ x o) (below o (shift (<-rearrange gap
    (solveℚ #3 (λ xo yo e → ((xo ⊕ e) ⊕ e) ⊕ (yo ⊕ ⊝ xo) ≐ yo ⊕ (e ⊕ e)) Q.≈-refl (seq x o) (seq y o) (1/suc o)))))
  where
    o : ℕ
    o = odd k
    gap : 1/suc o +q 1/suc o <q seq y o +q (-q (seq x o))
    gap = Q.<-resp-≈ (Q.≈-sym (1/suc-odd k)) Q.≈-refl above

-- The order is also reflected.  This is still constructive: to prove
-- x ≤ y we must show a bound on each (rational, hence decidable)
-- difference y (2n+1) − x (2n+1), and a failure of that bound would
-- give y < x, contradicting the inclusion of cuts.
toCut-reflects-≤ : ∀ {x y} → toCut x D.≤ toCut y → x C.≤ y
toCut-reflects-≤ {x} {y} (D.≤ʳ f) = C.≤ʳ (C.nonneg λ n → Q.≮⇒≥ λ lt → absurd n lt)
  where
    absurd : ∀ n → seq y (odd n) +q (-q (seq x (odd n))) <q -q (1/suc n) → ⊥
    absurd n lt = D.∉x sep (f (D.∈y sep))
      where
        sep : toCut y D.< toCut x
        sep = toCut-mono-< (C.<ʳ (C.pos n (<-rearrange lt
          (solveℚ #3 (λ xo yo e → e ⊕ (⊝ e) ≐ (xo ⊕ ⊝ yo) ⊕ (yo ⊕ ⊝ xo))
                  Q.≈-refl (seq x (odd n)) (seq y (odd n)) (1/suc n)))))

toCut-reflects-< : ∀ {x y} → toCut x D.< toCut y → x C.< y
toCut-reflects-< (D.<ʳ q q∉x q∈y) = C.≤-<-trans (∉⇒≤ι q∉x) (∈⇒ι< q∈y)

-- Different Cauchy reals have different cuts.
toCut-injective : ∀ {x y} → toCut x D.≃ toCut y → x C.≃ y
toCut-injective (D.≃ʳ x≤y y≤x) = C.≤-antisym (toCut-reflects-≤ x≤y) (toCut-reflects-≤ y≤x)

-- The cut of the constant sequence q is the cut of q.
toCut-ι : ∀ q → toCut (C.ι q) D.≃ D.ι q
toCut-ι q = D.≃ʳ (D.≤ʳ to) (D.≤ʳ from)
  where
    to : ∀ {p} → Below (C.ι q) p → p <q q
    to (below n lt) = Q.<-trans lt (Q.-pos< (1/suc-pos n) q)
    from : ∀ {p} → p <q q → Below (C.ι q) p
    from {p} p<q = below n (to- (<-rearrange small
        (solveℚ #3 (λ p q e → p ⊕ (q ⊕ ⊝ p) ≐ (q ⊕ ⊝ e) ⊕ e) Q.≈-refl p q (1/suc n))))
      where
        n : ℕ
        n = proj₁ (1/suc-< (<⇒0<+- p<q))
        small : 1/suc n <q q +q (-q p)
        small = proj₂ (1/suc-< (<⇒0<+- p<q))

------------------------------------------------------------------------
-- 4. Addition
------------------------------------------------------------------------

-- The cut of a sum is the sum of the cuts.  One inclusion splits the
-- left end of an interval of x + y into left ends of intervals of x and
-- y; the other goes through the order of the Cauchy reals.
toCut-+ : ∀ x y → toCut (x C.+ y) D.≃ toCut x D.+ toCut y
toCut-+ x y = D.≃ʳ (D.≤ʳ to) (D.≤ʳ from)
  where
    to : ∀ {p} → Below (x C.+ y) p → D.L (toCut x D.+ toCut y) p
    to {p} (below n lt) = build (split lt′)
      where
        o : ℕ
        o = odd n
        e : ℚ
        e = 1/suc o
        lt′ : p <q (seq x o +q (-q e)) +q (seq y o +q (-q e))
        lt′ = <-rearrange
          (Q.<-resp-≈ Q.≈-refl (Q.+-cong (Q.≈-refl {seq x o +q seq y o}) (Q.-‿cong (Q.≈-sym (1/suc-odd n)))) (from- lt))
          (solveℚ #4 (λ p xo yo e → p ⊕ ((xo ⊕ yo) ⊕ ⊝ (e ⊕ e)) ≐ ((xo ⊕ ⊝ e) ⊕ (yo ⊕ ⊝ e)) ⊕ p)
                  Q.≈-refl p (seq x o) (seq y o) e)
        build : Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (a <q seq x o +q (-q e) × b <q seq y o +q (-q e) × p <q a +q b) →
                D.L (toCut x D.+ toCut y) p
        build (a , b , a< , b< , p<ab) = a , b , below o (to- a<) , below o (to- b<) , p<ab
    from : ∀ {p} → D.L (toCut x D.+ toCut y) p → Below (x C.+ y) p
    from {p} (a , b , a∈x , b∈y , p<ab) = ι<⇒∈ (C.<-trans (C.ι-mono-< p<ab)
      (C.<-resp-≃ (C.≃-sym (C.ι-+ a b)) C.≃-refl
        (C.<-trans (C.+-monoʳ-< (C.ι b) (∈⇒ι< a∈x)) (C.+-monoˡ-< x (∈⇒ι< b∈y)))))

-- Hence the cut map also preserves negation: −x is the inverse of x for
-- the Cauchy sum, so its cut is the inverse of the cut of x.  (This
-- uses Chapter 5's x + (−x) = 0 for cuts, whose proof is classical.)
toCut-neg : ∀ x → toCut (C.- x) D.≃ D.- toCut x
toCut-neg x = begin
  u                       ≈⟨ D.≃-sym (D.+-identityʳ u) ⟩
  u D.+ D.0ℝ              ≈⟨ D.+-cong (D.≃-refl {u}) (D.≃-sym (D.+-inverseʳ v)) ⟩
  u D.+ (v D.+ D.- v)     ≈⟨ D.≃-sym (D.+-assoc u v (D.- v)) ⟩
  (u D.+ v) D.+ D.- v     ≈⟨ D.+-cong sum≃0 (D.≃-refl {D.- v}) ⟩
  D.0ℝ D.+ D.- v          ≈⟨ D.+-identityˡ (D.- v) ⟩
  D.- v                   ∎
  where
    open SetoidReasoning (AbelianGroup.setoid D.ℝ-+-abelianGroup)
    u v : D.ℝ
    u = toCut (C.- x)
    v = toCut x
    sum≃0 : u D.+ v D.≃ D.0ℝ
    sum≃0 = D.≃-trans (D.≃-sym (toCut-+ (C.- x) x)) (D.≃-trans (toCut-cong (C.+-inverseˡ x)) (toCut-ι 0ℚ))

------------------------------------------------------------------------
-- 5. From cuts to Cauchy sequences
--
-- This direction is classical: Chapter 5's `approx` finds, for every
-- rational w > 0, an element a of the cut with a + w outside it, and it
-- does so with excluded middle.  With w = 1/(n+1) we get the n-th term
-- of a regular sequence.
------------------------------------------------------------------------

-- (Opaque, so that the type checker never unfolds the classical search.)
opaque
  approximant : D.ℝ → ℕ → ℚ
  approximant c n = proj₁ (D.approx c (1/suc-pos n))

  approximant-∈ : ∀ c n → D.L c (approximant c n)
  approximant-∈ c n = proj₁ (proj₂ (D.approx c (1/suc-pos n)))

  approximant-∉ : ∀ c n → ¬ D.L c (approximant c n +q 1/suc n)
  approximant-∉ c n = proj₂ (proj₂ (D.approx c (1/suc-pos n)))

-- Any approximant is below any other one plus its error.
approximant-< : ∀ c m n → approximant c m <q approximant c n +q 1/suc n
approximant-< c m n = D.below c (approximant-∈ c m) (approximant-∉ c n)

-- The approximants form a regular sequence.
fromCut : D.ℝ → C.ℝ
seq (fromCut c) n   = approximant c n
reg (fromCut c) m n = C.∼⇒∣-∣≤ (close (widenˡ (approximant-< c m n) (1/suc-nonneg m))
                                      (widenʳ (approximant-< c n m) (1/suc-nonneg n)))

-- Surjectivity: every cut is the cut of a Cauchy real.
toCut-fromCut : ∀ c → toCut (fromCut c) D.≃ c
toCut-fromCut c = D.≃ʳ (D.≤ʳ to) (D.≤ʳ from)
  where
    to : ∀ {p} → Below (fromCut c) p → D.L c p
    to (below n lt) = D.down c (approximant-∈ c n) (Q.<-trans lt (Q.-pos< (1/suc-pos n) (approximant c n)))
    from : ∀ {p} → D.L c p → Below (fromCut c) p
    from {p} p∈c = helper (D.rounded c p∈c)
      where
        helper : ∃[ q ] (p <q q × D.L c q) → Below (fromCut c) p
        helper (q , p<q , q∈c) = below n (shift (<-rearrange
            (+-mono-<-≤ small (Q.<⇒≤ (D.below c q∈c (approximant-∉ c n))))
            (solveℚ #4 (λ p q a e → (p ⊕ e) ⊕ ((q ⊕ ⊝ p) ⊕ (a ⊕ e)) ≐ a ⊕ (κ (⁺ 2) ⊛ e ⊕ q))
                    Q.≈-refl p q (approximant c n) (1/suc n))))
          where
            0<δ : 0ℚ <q q +q (-q p)
            0<δ = <⇒0<+- p<q
            n : ℕ
            n = proj₁ (1/suc-small 1 0<δ)
            small : ↑ (⁺ 2) *q 1/suc n <q q +q (-q p)
            small = proj₂ (1/suc-small 1 0<δ)

-- The other round trip: approximating the cut of x gives back x.
fromCut-toCut : ∀ x → fromCut (toCut x) C.≃ x
fromCut-toCut x = C.∼⇒≃ λ n → close (up n (approximant-∈ (toCut x) n)) (lo n)
  where
    up : ∀ n {a} → Below x a → a ≤q seq x n +q (1/suc n +q 1/suc n)
    up n {a} (below k lt) = ≤-rearrange
      (Q.<⇒≤ (+-mono-<-≤ (from- lt) (Q.+-mono-≤ (upper (reg∼ x k n)) (1/suc-nonneg n))))
      (solveℚ #5 (λ a xk xn ek en → a ⊕ ((xk ⊕ ⊝ ek) ⊕ ((xn ⊕ (ek ⊕ en)) ⊕ en))
                                  ≐ (xn ⊕ (en ⊕ en)) ⊕ (a ⊕ (xk ⊕ κ 0ℤ)))
              Q.≈-refl a (seq x k) (seq x n) (1/suc k) (1/suc n))
    lo : ∀ n → seq x n ≤q approximant (toCut x) n +q (1/suc n +q 1/suc n)
    lo n = Q.≤-resp-≈ Q.≈-refl (Q.+-assoc (approximant (toCut x) n) (1/suc n) (1/suc n))
             (unshift-≤ (Q.≮⇒≥ λ lt → approximant-∉ (toCut x) n (below n lt)))

-- Consequences: fromCut respects equality, order, rationals and sums.
fromCut-cong : ∀ {c d} → c D.≃ d → fromCut c C.≃ fromCut d
fromCut-cong {c} {d} c≃d =
  toCut-injective (D.≃-trans (toCut-fromCut c) (D.≃-trans c≃d (D.≃-sym (toCut-fromCut d))))

fromCut-mono-≤ : ∀ {c d} → c D.≤ d → fromCut c C.≤ fromCut d
fromCut-mono-≤ {c} {d} c≤d =
  toCut-reflects-≤ (D.≤-resp-≃ (D.≃-sym (toCut-fromCut c)) (D.≃-sym (toCut-fromCut d)) c≤d)

fromCut-ι : ∀ q → fromCut (D.ι q) C.≃ C.ι q
fromCut-ι q = toCut-injective (D.≃-trans (toCut-fromCut (D.ι q)) (D.≃-sym (toCut-ι q)))

fromCut-+ : ∀ c d → fromCut (c D.+ d) C.≃ fromCut c C.+ fromCut d
fromCut-+ c d = toCut-injective (D.≃-trans (toCut-fromCut (c D.+ d))
  (D.≃-trans (D.+-cong (D.≃-sym (toCut-fromCut c)) (D.≃-sym (toCut-fromCut d)))
             (D.≃-sym (toCut-+ (fromCut c) (fromCut d)))))

------------------------------------------------------------------------
-- 6. The two constructions are isomorphic
--
-- As ordered additive structures containing ℚ: a bijection (up to the
-- two equalities) that preserves and reflects the order and preserves
-- the rationals and addition.  Only the inverse map needs excluded
-- middle.
------------------------------------------------------------------------

record Isomorphism : Set₁ where
  field
    to           : C.ℝ → D.ℝ
    from         : D.ℝ → C.ℝ
    to-cong      : ∀ {x y} → x C.≃ y → to x D.≃ to y
    from-cong    : ∀ {c d} → c D.≃ d → from c C.≃ from d
    to-from      : ∀ c → to (from c) D.≃ c
    from-to      : ∀ x → from (to x) C.≃ x
    to-ι         : ∀ q → to (C.ι q) D.≃ D.ι q
    to-+         : ∀ x y → to (x C.+ y) D.≃ to x D.+ to y
    to-neg       : ∀ x → to (C.- x) D.≃ D.- to x
    to-mono-≤    : ∀ {x y} → x C.≤ y → to x D.≤ to y
    to-reflects-≤ : ∀ {x y} → to x D.≤ to y → x C.≤ y
    to-mono-<    : ∀ {x y} → x C.< y → to x D.< to y
    to-reflects-< : ∀ {x y} → to x D.< to y → x C.< y

cauchy≅dedekind : Isomorphism
cauchy≅dedekind = record
  { to            = toCut
  ; from          = fromCut
  ; to-cong       = toCut-cong
  ; from-cong     = fromCut-cong
  ; to-from       = toCut-fromCut
  ; from-to       = fromCut-toCut
  ; to-ι          = toCut-ι
  ; to-+          = toCut-+
  ; to-neg        = toCut-neg
  ; to-mono-≤     = toCut-mono-≤
  ; to-reflects-≤ = toCut-reflects-≤
  ; to-mono-<     = toCut-mono-<
  ; to-reflects-< = toCut-reflects-<
  }
