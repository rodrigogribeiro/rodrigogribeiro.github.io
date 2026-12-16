------------------------------------------------------------------------
-- Chapter 5 — Real numbers
--
--   5.1 Dedekind cuts
--   5.2 Order relation and operations on cuts; multiplication; ℝ is an
--       ordered field; completeness and the Archimedean property;
--       √2 is irrational but it is a real number
--   5.3 Decimal representation of real numbers
--   5.4 ℝ is not countable; the Continuum Hypothesis
--
-- A real number is a Dedekind cut: a set of rationals (the "lower part"
-- of the cut) that is non-empty, not all of ℚ, closed downwards, and has
-- no largest element.  The rational q corresponds to the cut of the
-- rationals smaller than q; √2 corresponds to {p | p < 0 or p² < 2}.
--
-- This chapter uses classical logic (the module Classical): comparing two
-- arbitrary cuts, or forming suprema, needs the law of excluded middle.
--
-- Note on --lossy-unification: the operations on cuts (_+_, -_) are
-- ordinary functions that compute to records.  When the type checker
-- must solve an equation such as  ?x + ?y = a + (b + c),  it would
-- otherwise unfold both sides into records and compare their fields,
-- which is extremely slow.  With this (sound) option it simply matches
-- the arguments: ?x = a, ?y = b + c.
------------------------------------------------------------------------

{-# OPTIONS --lossy-unification #-}

module Ch5Reals where

open import Level using (Level; 0ℓ) renaming (suc to lsuc)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.AbelianGroup as AbelianGroupProperties
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Ch1Preliminaries using (Setoid; IsEquivalence)
open import Classical
import Ch2Naturals as N
open N using (ℕ; zero; suc)
open N.Literals
open N.Arity
import Ch3Integers as Z
open Z using (ℤ; ⁺_; 0ℤ; 1ℤ)
import Ch4Rationals as Q
open Q using (ℚ; 0ℚ; 1ℚ; ↑_; ½; half)
  renaming (_≈_ to _≈q_; _≤_ to _≤q_; _<_ to _<q_;
            _+_ to _+q_; _*_ to _*q_; -_ to -q_; _-_ to _-q_)
open Q.ℚ-Solver using () renaming
  (solve to solveℚ; _:+_ to _⊕_; _:*_ to _⊛_; :-_ to ⊝_; _:=_ to _≐_; con to κ)

private
  module QR = Q.≈-Reasoning

------------------------------------------------------------------------
-- 5.1 Dedekind cuts

record ℝ : Set₁ where
  constructor cut
  field
    L         : ℚ → Set                                 -- the lower part
    L-resp    : ∀ {p q} → p ≈q q → L p → L q             -- a set of classes
    inhabited : ∃[ p ] L p                               -- not empty
    bounded   : ∃[ q ] (¬ L q)                           -- not all of ℚ
    down      : ∀ {p q} → L q → p <q q → L p             -- closed downwards
    rounded   : ∀ {p} → L p → ∃[ q ] (p <q q × L q)      -- no largest element
open ℝ public

-- Elements of the lower part are smaller than those outside it.
below : ∀ x {p q} → L x p → ¬ L x q → p <q q
below x {p} {q} p∈x q∉x with Q.compare p q
... | Q.tri< p<q = p<q
... | Q.tri≈ p≈q = ⊥-elim (q∉x (L-resp x p≈q p∈x))
... | Q.tri> q<p = ⊥-elim (q∉x (down x p∈x q<p))

-- Membership respects the order: if q ∉ x and q ≤ p then p ∉ x.
∉-up : ∀ x {p q} → ¬ L x q → q ≤q p → ¬ L x p
∉-up x q∉x q≤p p∈x = Q.≤⇒≯ q≤p (below x p∈x q∉x)

-- The embedding of ℚ: the cut of the rationals smaller than q.
ι : ℚ → ℝ
ι q = record
  { L         = λ p → p <q q
  ; L-resp    = λ p≈p′ p<q → Q.<-resp-≈ p≈p′ Q.≈-refl p<q
  ; inhabited = q -q 1ℚ , Q.below q
  ; bounded   = q , Q.<-irrefl
  ; down      = λ q′<q p<q′ → Q.<-trans p<q′ q′<q
  ; rounded   = λ {p} p<q → Q.mid p q , Q.density p<q
  }

0ℝ 1ℝ : ℝ
0ℝ = ι 0ℚ
1ℝ = ι 1ℚ

------------------------------------------------------------------------
-- 5.2 The order relation on cuts
--
-- x ≤ y when the lower part of x is contained in that of y; two cuts are
-- equal when each is contained in the other.

infix 4 _≤_ _<_ _≃_

record _≤_ (x y : ℝ) : Set where
  constructor ≤ʳ
  field
    ⊆ : ∀ {p} → L x p → L y p
open _≤_ public

record _≃_ (x y : ℝ) : Set where
  constructor ≃ʳ
  field
    ≤₁ : x ≤ y
    ≤₂ : y ≤ x
open _≃_ public

-- x < y when some rational lies in y but not in x.
record _<_ (x y : ℝ) : Set where
  constructor <ʳ
  field
    witness : ℚ
    ∉x      : ¬ L x witness
    ∈y      : L y witness
open _<_ public

≤-refl : ∀ {x} → x ≤ x
≤-refl = ≤ʳ (λ p → p)

≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
≤-trans (≤ʳ f) (≤ʳ g) = ≤ʳ (λ p → g (f p))

≃-refl : ∀ {x} → x ≃ x
≃-refl = ≃ʳ ≤-refl ≤-refl

≃-sym : ∀ {x y} → x ≃ y → y ≃ x
≃-sym (≃ʳ a b) = ≃ʳ b a

≃-trans : ∀ {x y z} → x ≃ y → y ≃ z → x ≃ z
≃-trans (≃ʳ a b) (≃ʳ c d) = ≃ʳ (≤-trans a c) (≤-trans d b)

≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≃ y
≤-antisym = ≃ʳ

≤-resp-≃ : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x ≤ y → x′ ≤ y′
≤-resp-≃ (≃ʳ _ x′≤x) (≃ʳ y≤y′ _) x≤y = ≤-trans x′≤x (≤-trans x≤y y≤y′)

-- Any two cuts are comparable (this uses excluded middle).
≤-total : ∀ x y → x ≤ y ⊎ y ≤ x
≤-total x y with excluded-middle (x ≤ y)
... | inj₁ x≤y = inj₁ x≤y
... | inj₂ ¬x≤y with excluded-middle (∃[ p ] (L x p × ¬ L y p))
...   | inj₂ ¬∃ = ⊥-elim (¬x≤y (≤ʳ λ {p} p∈x → ¬¬-elim λ p∉y → ¬∃ (p , p∈x , p∉y)))
...   | inj₁ (p , p∈x , p∉y) = inj₂ (≤ʳ λ {q} q∈y → down x p∈x (below y q∈y p∉y))

-- The strict order.
<⇒≤ : ∀ {x y} → x < y → x ≤ y
<⇒≤ {x} {y} (<ʳ p p∉x p∈y) = ≤ʳ λ {q} q∈x → down y p∈y (below x q∈x p∉x)

<-irrefl : ∀ {x} → ¬ (x < x)
<-irrefl (<ʳ p p∉x p∈x) = p∉x p∈x

<⇒≱ : ∀ {x y} → x < y → ¬ (y ≤ x)
<⇒≱ (<ʳ p p∉x p∈y) (≤ʳ f) = p∉x (f p∈y)

≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
≤-<-trans (≤ʳ f) (<ʳ p p∉y p∈z) = <ʳ p (λ p∈x → p∉y (f p∈x)) p∈z

<-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
<-≤-trans (<ʳ p p∉x p∈y) (≤ʳ g) = <ʳ p p∉x (g p∈y)

<-trans : ∀ {x y z} → x < y → y < z → x < z
<-trans x<y y<z = <-≤-trans x<y (<⇒≤ y<z)

<-resp-≃ : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x < y → x′ < y′
<-resp-≃ (≃ʳ _ x′≤x) (≃ʳ y≤y′ _) x<y = ≤-<-trans x′≤x (<-≤-trans x<y y≤y′)

-- Not ≤ means >.
≰⇒> : ∀ {x y} → ¬ (x ≤ y) → y < x
≰⇒> {x} {y} ¬x≤y with ¬∀⇒∃¬ {P = λ p → L x p → L y p} (λ f → ¬x≤y (≤ʳ λ {p} → f p))
... | p , ¬imp with excluded-middle (L x p)
...   | inj₁ p∈x = <ʳ p (λ p∈y → ¬imp (λ _ → p∈y)) p∈x
...   | inj₂ p∉x = ⊥-elim (¬imp (λ p∈x → ⊥-elim (p∉x p∈x)))

-- Trichotomy.
data Tri (x y : ℝ) : Set₁ where
  tri< : x < y → Tri x y
  tri≃ : x ≃ y → Tri x y
  tri> : y < x → Tri x y

compare : ∀ x y → Tri x y
compare x y with excluded-middle (x ≤ y) | excluded-middle (y ≤ x)
... | inj₁ x≤y | inj₁ y≤x = tri≃ (≃ʳ x≤y y≤x)
... | inj₁ x≤y | inj₂ ¬y≤x = tri< (≰⇒> ¬y≤x)
... | inj₂ ¬x≤y | _ = tri> (≰⇒> ¬x≤y)

------------------------------------------------------------------------
-- The embedding of ℚ preserves and reflects the order.

ι-mono-≤ : ∀ {p q} → p ≤q q → ι p ≤ ι q
ι-mono-≤ p≤q = ≤ʳ λ r<p → Q.<-≤-trans r<p p≤q

ι-mono-< : ∀ {p q} → p <q q → ι p < ι q
ι-mono-< {p} {q} p<q = <ʳ p Q.<-irrefl p<q

ι-cancel-< : ∀ {p q} → ι p < ι q → p <q q
ι-cancel-< {p} {q} (<ʳ r r≮p r<q) = Q.≤-<-trans (Q.≮⇒≥ r≮p) r<q

ι-cong : ∀ {p q} → p ≈q q → ι p ≃ ι q
ι-cong p≈q = ≃ʳ (ι-mono-≤ (Q.≤-reflexive p≈q)) (ι-mono-≤ (Q.≤-reflexive (Q.≈-sym p≈q)))

ι-injective : ∀ {p q} → ι p ≃ ι q → p ≈q q
ι-injective {p} {q} (≃ʳ p≤q q≤p) with Q.compare p q
... | Q.tri< p<q = ⊥-elim (<⇒≱ (ι-mono-< p<q) q≤p)
... | Q.tri≈ p≈q = p≈q
... | Q.tri> q<p = ⊥-elim (<⇒≱ (ι-mono-< q<p) p≤q)

-- A rational is in the lower part of x exactly when it is below x.
∈⇒ι< : ∀ {x p} → L x p → ι p < x
∈⇒ι< {x} {p} p∈x with rounded x p∈x
... | q , p<q , q∈x = <ʳ q (λ q<p → Q.<-irrefl (Q.<-trans p<q q<p)) q∈x

ι<⇒∈ : ∀ {x p} → ι p < x → L x p
ι<⇒∈ {x} {p} (<ʳ q q≮p q∈x) with Q.compare p q
... | Q.tri< p<q = down x q∈x p<q
... | Q.tri≈ p≈q = L-resp x (Q.≈-sym p≈q) q∈x
... | Q.tri> q<p = ⊥-elim (q≮p q<p)

-- ℚ is dense in ℝ: between two reals there is a rational.
ℚ-dense : ∀ {x y} → x < y → ∃[ q ] (x < ι q × ι q < y)
ℚ-dense {x} {y} (<ʳ p p∉x p∈y) with rounded y p∈y
... | q , p<q , q∈y = Q.mid p q ,
      <ʳ p p∉x (proj₁ (Q.density p<q)) ,
      <ʳ q (λ q<m → Q.<-irrefl (Q.<-trans q<m (proj₂ (Q.density p<q)))) q∈y

------------------------------------------------------------------------
-- Auxiliary facts about ℚ used with cuts.

private
  -- Moving a term across an inequality.
  shiftˡ : ∀ {p a b} → p <q a +q b → p -q a <q b
  shiftˡ {p} {a} {b} lt = Q.<-resp-≈ (Q.≈-sym (Q.-‿def p a))
    (solveℚ #2 (λ a b → (a ⊕ b) ⊕ (⊝ a) ≐ b) Q.≈-refl a b) (Q.+-monoˡ-< (-q a) lt)

  shiftʳ : ∀ {p a b} → p <q a +q b → p -q b <q a
  shiftʳ {p} {a} {b} lt = Q.<-resp-≈ (Q.≈-sym (Q.-‿def p b))
    (solveℚ #2 (λ a b → (a ⊕ b) ⊕ (⊝ b) ≐ a) Q.≈-refl a b) (Q.+-monoˡ-< (-q b) lt)

  unshiftˡ : ∀ {p a b} → p -q a <q b → p <q a +q b
  unshiftˡ {p} {a} {b} lt = Q.<-resp-≈
    (Q.≈-trans (Q.+-cong (Q.-‿def p a) (Q.≈-refl {a})) (solveℚ #2 (λ p a → (p ⊕ (⊝ a)) ⊕ a ≐ p) Q.≈-refl p a))
    (Q.+-comm b a) (Q.+-monoˡ-< a lt)

  -- m = a + (m − a) = (m − a) + a
  around-l : ∀ {p m} a → p <q m → p <q a +q (m -q a)
  around-l {p} {m} a p<m = Q.<-resp-≈ Q.≈-refl
    (Q.≈-trans (solveℚ #2 (λ m a → m ≐ a ⊕ (m ⊕ (⊝ a))) Q.≈-refl m a)
               (Q.+-cong (Q.≈-refl {a}) (Q.≈-sym (Q.-‿def m a)))) p<m

  around-r : ∀ {p m} c → p <q m → p <q (m -q c) +q c
  around-r {p} {m} c p<m = Q.<-resp-≈ Q.≈-refl
    (Q.≈-trans (solveℚ #2 (λ m c → m ≐ (m ⊕ (⊝ c)) ⊕ c) Q.≈-refl m c)
               (Q.+-cong (Q.≈-sym (Q.-‿def m c)) (Q.≈-refl {c}))) p<m

  -- a < a′ and b < b′ give a + b < a′ + b′.
  +-mono-< : ∀ {a a′ b b′} → a <q a′ → b <q b′ → a +q b <q a′ +q b′
  +-mono-< {a} {a′} {b} {b′} a<a′ b<b′ = Q.<-trans (Q.+-monoˡ-< b a<a′) (Q.+-monoʳ-< a′ b<b′)

  -- p < m and m + (p − m) …: for p < q, p < q + (p − m) where m = mid p q.
  mid-lemma : ∀ {p q} → p <q q → p <q q +q (p -q Q.mid p q)
  mid-lemma {p} {q} p<q = Q.<-resp-≈ (Q.+-identityʳ p) eq
                            (Q.+-monoʳ-< p (Q.<⇒0<- (proj₂ (Q.density p<q))))
    where
      m = Q.mid p q
      eq : p +q (q -q m) ≈q q +q (p -q m)
      eq = Q.≈-trans (Q.+-cong (Q.≈-refl {p}) (Q.-‿def q m))
           (Q.≈-trans (solveℚ #3 (λ p q m → p ⊕ (q ⊕ (⊝ m)) ≐ q ⊕ (p ⊕ (⊝ m))) Q.≈-refl p q m)
                      (Q.+-cong (Q.≈-refl {q}) (Q.≈-sym (Q.-‿def p m))))

------------------------------------------------------------------------
-- Addition of cuts:  x + y = { p | p < a + b for some a ∈ x, b ∈ y }.

infixl 6 _+_

_+_ : ℝ → ℝ → ℝ
x + y = record
  { L         = λ p → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (L x a × L y b × p <q a +q b)
  ; L-resp    = λ { p≈p′ (a , b , a∈x , b∈y , p<ab) → a , b , a∈x , b∈y , Q.<-resp-≈ p≈p′ Q.≈-refl p<ab }
  ; inhabited = let (a , a∈x) = inhabited x ; (b , b∈y) = inhabited y
                in (a +q b) -q 1ℚ , a , b , a∈x , b∈y , Q.below (a +q b)
  ; bounded   = let (a′ , a′∉x) = bounded x ; (b′ , b′∉y) = bounded y
                in a′ +q b′ , λ { (a , b , a∈x , b∈y , lt) →
                     Q.<-irrefl (Q.<-trans lt (+-mono-< (below x a∈x a′∉x) (below y b∈y b′∉y))) }
  ; down      = λ { (a , b , a∈x , b∈y , q<ab) p<q → a , b , a∈x , b∈y , Q.<-trans p<q q<ab }
  ; rounded   = λ { {p} (a , b , a∈x , b∈y , p<ab) →
                     Q.mid p (a +q b) , proj₁ (Q.density p<ab) , a , b , a∈x , b∈y , proj₂ (Q.density p<ab) }
  }

+-comm : ∀ x y → x + y ≃ y + x
+-comm x y = ≃ʳ (≤ʳ (swap {x} {y})) (≤ʳ (swap {y} {x}))
  where
    swap : ∀ {u v p} → L (u + v) p → L (v + u) p
    swap (a , b , a∈u , b∈v , lt) = b , a , b∈v , a∈u , Q.<-resp-≈ Q.≈-refl (Q.+-comm a b) lt

+-assoc : ∀ x y z → (x + y) + z ≃ x + (y + z)
+-assoc x y z = ≃ʳ (≤ʳ there) (≤ʳ back)
  where
    there : ∀ {p} → L ((x + y) + z) p → L (x + (y + z)) p
    there {p} (s , c , (a , b , a∈x , b∈y , s<ab) , c∈z , p<sc) =
      a , m -q a , a∈x , (b , c , b∈y , c∈z , shiftˡ m<a[bc]) , around-l a (proj₁ (Q.density p<abc))
      where
        p<abc : p <q (a +q b) +q c
        p<abc = Q.<-trans p<sc (Q.+-monoˡ-< c s<ab)
        m : ℚ
        m = Q.mid p ((a +q b) +q c)
        m<a[bc] : m <q a +q (b +q c)
        m<a[bc] = Q.<-resp-≈ Q.≈-refl (Q.+-assoc a b c) (proj₂ (Q.density p<abc))
    back : ∀ {p} → L (x + (y + z)) p → L ((x + y) + z) p
    back {p} (a , t , a∈x , (b , c , b∈y , c∈z , t<bc) , p<at) =
      m -q c , c , (a , b , a∈x , b∈y , shiftʳ m<[ab]c) , c∈z , around-r c (proj₁ (Q.density p<abc))
      where
        p<abc : p <q a +q (b +q c)
        p<abc = Q.<-trans p<at (Q.+-monoʳ-< a t<bc)
        m : ℚ
        m = Q.mid p (a +q (b +q c))
        m<[ab]c : m <q (a +q b) +q c
        m<[ab]c = Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.+-assoc a b c)) (proj₂ (Q.density p<abc))

-- 0 is the identity.
+-identityʳ : ∀ x → x + 0ℝ ≃ x
+-identityʳ x = ≃ʳ (≤ʳ to) (≤ʳ from)
  where
    to : ∀ {p} → L (x + 0ℝ) p → L x p
    to {p} (a , b , a∈x , b<0 , p<ab) =
      down x a∈x (Q.<-trans p<ab (Q.<-resp-≈ ≈ab (Q.+-identityʳ a) (Q.+-monoʳ-< a b<0)))
      where ≈ab : a +q b ≈q a +q b
            ≈ab = Q.≈-refl
    from : ∀ {p} → L x p → L (x + 0ℝ) p
    from {p} p∈x with rounded x p∈x
    ... | q , p<q , q∈x =
      q , p -q Q.mid p q , q∈x ,
      shiftˡ {a = Q.mid p q} {b = 0ℚ} (Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.+-identityʳ _)) (proj₁ (Q.density p<q))) ,
      mid-lemma p<q

+-identityˡ : ∀ x → 0ℝ + x ≃ x
+-identityˡ x = ≃-trans (+-comm 0ℝ x) (+-identityʳ x)

-- Addition is compatible with the order and with equality.
+-monoˡ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
+-monoˡ-≤ z (≤ʳ f) = ≤ʳ λ { (a , b , a∈x , b∈z , lt) → a , b , f a∈x , b∈z , lt }

+-monoʳ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
+-monoʳ-≤ z {x} {y} x≤y = ≤-resp-≃ (+-comm x z) (+-comm y z) (+-monoˡ-≤ z x≤y)

+-cong : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x + y ≃ x′ + y′
+-cong {x} {x′} {y} {y′} (≃ʳ a b) (≃ʳ c d) =
  ≃ʳ (≤-trans (+-monoˡ-≤ y a) (+-monoʳ-≤ x′ c)) (≤-trans (+-monoˡ-≤ y′ b) (+-monoʳ-≤ x d))

------------------------------------------------------------------------
-- The additive inverse:  −x = { p | −p − r ∉ x for some rational r > 0 }.

private
  -- −(−p − r) − r′ ≈ p + (r − r′)  and similar rearrangements
  neg-subq : ∀ p r → -q (-q p -q r) -q r ≈q p
  neg-subq p r = Q.≈-trans (Q.-‿def _ r)
    (Q.≈-trans (Q.+-cong (Q.-‿cong (Q.-‿def (-q p) r)) (Q.≈-refl { -q r }))
               (solveℚ #2 (λ p r → (⊝ ((⊝ p) ⊕ (⊝ r))) ⊕ (⊝ r) ≐ p) Q.≈-refl p r))

  -q-r≈ : ∀ p r → -q p -q r ≈q (-q p) +q (-q r)
  -q-r≈ p r = Q.-‿def (-q p) r

-_ : ℝ → ℝ
- x = record
  { L         = λ p → Σ[ r ∈ ℚ ] (0ℚ <q r × ¬ L x (-q p -q r))
  ; L-resp    = λ { {p} {p′} p≈p′ (r , 0<r , ∉) → r , 0<r ,
                    λ ∈ → ∉ (L-resp x (cong-sub p≈p′ r) ∈) }
  ; inhabited = let (s , s∉x) = bounded x in
                -q s -q 1ℚ , 1ℚ , Q.0<1 , λ ∈ → s∉x (L-resp x (neg-subq s 1ℚ) ∈)
  ; bounded   = let (a , a∈x) = inhabited x in
                -q a , λ { (r , 0<r , ∉) → ∉ (down x a∈x (lemma a r 0<r)) }
  ; down      = λ { {p} {q} (r , 0<r , ∉) p<q → r , 0<r ,
                    λ ∈ → ∉ (down x ∈ (step p<q r)) }
  ; rounded   = λ { {p} (r , 0<r , ∉) → p +q half r , Q.<+pos (Q.half-pos 0<r) p , half r , Q.half-pos 0<r ,
                    λ ∈ → ∉ (L-resp x (shift p r) ∈) }
  }
  where
    -- −(−a) − r < a for r > 0
    lemma : ∀ a r → 0ℚ <q r → -q (-q a) -q r <q a
    lemma a r 0<r = Q.<-resp-≈ e Q.≈-refl (Q.-pos< 0<r a)
      where
        dneg : -q (-q a) ≈q a
        dneg = solveℚ #1 (λ a → ⊝ (⊝ a) ≐ a) Q.≈-refl a
        e : a -q r ≈q -q (-q a) -q r
        e = Q.≈-trans (Q.-‿def a r)
              (Q.≈-trans (Q.+-cong (Q.≈-sym dneg) (Q.≈-refl { -q r })) (Q.≈-sym (Q.-‿def (-q (-q a)) r)))
    -- p ≈ p′ ⇒ −p′ − r ≈ −p − r
    cong-sub : ∀ {p p′} → p ≈q p′ → ∀ r → -q p′ -q r ≈q -q p -q r
    cong-sub {p} {p′} p≈p′ r = Q.≈-trans (Q.-‿def (-q p′) r)
      (Q.≈-trans (Q.+-cong (Q.-‿cong (Q.≈-sym p≈p′)) (Q.≈-refl { -q r })) (Q.≈-sym (Q.-‿def (-q p) r)))
    -- p < q ⇒ −q − r < −p − r
    step : ∀ {p q} → p <q q → ∀ r → -q q -q r <q -q p -q r
    step {p} {q} p<q r = Q.<-resp-≈ (Q.≈-sym (Q.-‿def (-q q) r)) (Q.≈-sym (Q.-‿def (-q p) r))
                           (Q.+-monoˡ-< (-q r) (Q.neg-anti-< p<q))
    -- −(p + r/2) − r/2 ≈ −p − r
    shift : ∀ p r → -q (p +q half r) -q half r ≈q -q p -q r
    shift p r = Q.≈-trans (Q.-‿def _ (half r))
      (Q.≈-trans (solveℚ #2 (λ p h → (⊝ (p ⊕ h)) ⊕ (⊝ h) ≐ (⊝ p) ⊕ (⊝ (h ⊕ h))) Q.≈-refl p (half r))
      (Q.≈-trans (Q.+-cong (Q.≈-refl { -q p }) (Q.-‿cong (Q.half+half r))) (Q.≈-sym (Q.-‿def (-q p) r))))

------------------------------------------------------------------------
-- Approximation: for every rational w > 0 there is a ∈ x with a + w ∉ x.

private
  ↑-+-ℤ : ∀ x y → ↑ (x Z.+ y) ≈q ↑ x +q ↑ y
  ↑-+-ℤ x y = Q.≈-trans (Q.↑-cong (Z.≈-sym (Z.+ᶜ≈+ x y))) (Q.↑-+ x y)

  ↑⁺suc : ∀ m → ↑ (⁺ suc m) ≈q ↑ (⁺ m) +q 1ℚ
  ↑⁺suc m = Q.≈-trans (Q.↑-cong (Z.≈-sym (Z.⁺-suc m)))
                      (Q.≈-trans (↑-+-ℤ 1ℤ (⁺ m)) (Q.+-comm 1ℚ (↑ (⁺ m))))

approx : ∀ x {w} → 0ℚ <q w → Σ[ a ∈ ℚ ] (L x a × ¬ L x (a +q w))
approx x {w} 0<w = pick (proj₁ least) (proj₁ (proj₂ least)) (proj₂ (proj₂ least))
  where
    a₀ : ℚ
    a₀ = proj₁ (inhabited x)
    a₀∈x : L x a₀
    a₀∈x = proj₂ (inhabited x)
    s : ℚ
    s = proj₁ (bounded x)
    s∉x : ¬ L x s
    s∉x = proj₂ (bounded x)
    -- "a₀ + n·w is not in x"
    P : ℕ → Set
    P n = ¬ L x (a₀ +q ↑ (⁺ n) *q w)
    n₀ : ℕ
    n₀ = proj₁ (Q.archimedean-ε 0<w (s -q a₀))
    s<a₀+n₀w : s <q a₀ +q ↑ (⁺ n₀) *q w
    s<a₀+n₀w = unshiftˡ (proj₂ (Q.archimedean-ε 0<w (s -q a₀)))
    Pn₀ : P n₀
    Pn₀ = ∉-up x s∉x (Q.<⇒≤ s<a₀+n₀w)
    least : ∃[ n ] N.Least P n
    least = N.well-ordering P (λ n → decide (P n)) (n₀ , Pn₀)
    pick : ∀ n → P n → (∀ k → P k → n N.≤ k) → Σ[ a ∈ ℚ ] (L x a × ¬ L x (a +q w))
    pick zero P0 _ = ⊥-elim (P0 (L-resp x (Q.≈-sym (solveℚ #2 (λ a w → a ⊕ (κ 0ℤ ⊛ w) ≐ a) Q.≈-refl a₀ w)) a₀∈x))
    pick (suc m) Psm minimal =
      a₀ +q ↑ (⁺ m) *q w ,
      ¬¬-elim (λ Pm → N.<-irrefl (minimal m Pm)) ,
      λ ∈ → Psm (L-resp x eq ∈)
      where
        eq : (a₀ +q ↑ (⁺ m) *q w) +q w ≈q a₀ +q ↑ (⁺ suc m) *q w
        eq = Q.≈-trans (solveℚ #3 (λ a t w → (a ⊕ t ⊛ w) ⊕ w ≐ a ⊕ (t ⊕ κ 1ℤ) ⊛ w) Q.≈-refl a₀ (↑ (⁺ m)) w)
                       (Q.+-cong (Q.≈-refl {a₀}) (Q.*-cong (Q.≈-sym (↑⁺suc m)) (Q.≈-refl {w})))

------------------------------------------------------------------------
-- x + (−x) = 0

private
  half<self : ∀ {ε} → 0ℚ <q ε → half ε <q ε
  half<self {ε} 0<ε = Q.<-resp-≈ (Q.+-identityʳ (half ε)) (Q.half+half ε) (Q.+-monoʳ-< (half ε) (Q.half-pos 0<ε))

  neg-pos : ∀ {r} → 0ℚ <q r → -q r <q 0ℚ
  neg-pos 0<r = Q.<-resp-≈ Q.≈-refl Q.-0≈0 (Q.neg-anti-< 0<r)

+-inverseʳ : ∀ x → x + (- x) ≃ 0ℝ
+-inverseʳ x = ≃ʳ (≤ʳ to) (≤ʳ from)
  where
    to : ∀ {p} → L (x + (- x)) p → p <q 0ℚ
    to {p} (a , b , a∈x , (r , 0<r , ∉) , p<ab) = Q.<-trans p<ab (Q.<-trans step (neg-pos 0<r))
      where
        -- a < −b − r, so a + b < (−b − r) + b ≈ −r
        step : a +q b <q -q r
        step = Q.<-resp-≈ Q.≈-refl e (Q.+-monoˡ-< b (below x a∈x ∉))
          where
            e : (-q b -q r) +q b ≈q -q r
            e = Q.≈-trans (Q.+-cong (Q.-‿def (-q b) r) (Q.≈-refl {b}))
                          (solveℚ #2 (λ b r → ((⊝ b) ⊕ (⊝ r)) ⊕ b ≐ ⊝ r) Q.≈-refl b r)
    from : ∀ {p} → p <q 0ℚ → L (x + (- x)) p
    from {p} p<0 = a , b , a∈x , (w , 0<w , ∉′) , p<ab
      where
        ε : ℚ
        ε = -q p
        0<ε : 0ℚ <q ε
        0<ε = Q.<-resp-≈ Q.-0≈0 Q.≈-refl (Q.neg-anti-< p<0)
        w : ℚ
        w = half (half ε)
        0<w : 0ℚ <q w
        0<w = Q.half-pos (Q.half-pos 0<ε)
        a : ℚ
        a = proj₁ (approx x 0<w)
        a∈x : L x a
        a∈x = proj₁ (proj₂ (approx x 0<w))
        a+w∉x : ¬ L x (a +q w)
        a+w∉x = proj₂ (proj₂ (approx x 0<w))
        b : ℚ
        b = -q (a +q w) -q w
        ∉′ : ¬ L x (-q b -q w)
        ∉′ ∈ = a+w∉x (L-resp x (neg-subq (a +q w) w) ∈)
        -- a + b ≈ −(w + w) ≈ −(ε/2)
        ab≈ : a +q b ≈q -q half ε
        ab≈ = Q.≈-trans (Q.+-cong (Q.≈-refl {a}) (Q.-‿def (-q (a +q w)) w))
              (Q.≈-trans (solveℚ #2 (λ a w → a ⊕ ((⊝ (a ⊕ w)) ⊕ (⊝ w)) ≐ ⊝ (w ⊕ w)) Q.≈-refl a w)
                         (Q.-‿cong (Q.half+half (half ε))))
        p<ab : p <q a +q b
        p<ab = Q.<-resp-≈ (solveℚ #1 (λ p → ⊝ (⊝ p) ≐ p) Q.≈-refl p) (Q.≈-sym ab≈)
                 (Q.neg-anti-< (half<self 0<ε))

+-inverseˡ : ∀ x → (- x) + x ≃ 0ℝ
+-inverseˡ x = ≃-trans (+-comm (- x) x) (+-inverseʳ x)

-- Negation reverses the order and respects equality.
neg-anti-≤ : ∀ {x y} → x ≤ y → - y ≤ - x
neg-anti-≤ (≤ʳ f) = ≤ʳ λ { (r , 0<r , ∉) → r , 0<r , λ ∈ → ∉ (f ∈) }

-‿cong : ∀ {x y} → x ≃ y → - x ≃ - y
-‿cong (≃ʳ a b) = ≃ʳ (neg-anti-≤ b) (neg-anti-≤ a)

------------------------------------------------------------------------
-- 5.2 (continued) Multiplication of real numbers
--
-- This part defines the product of two real numbers (Dedekind cuts),
-- proves the field laws, the existence of multiplicative inverses and
-- the compatibility with the order, and concludes that ℝ is an ordered
-- field.
--
-- The construction has two layers.
--
--   1. For cuts that "only look at their non-negative part" there is a
--      direct product (Rudin):
--
--          x ⊙ y = { p | p < 0 }  ∪  { p | p < a·b, a ∈ x, b ∈ y, a, b ≥ 0 }.
--
--      It is defined for all cuts, but it only sees the non-negative
--      elements of x and y: for x, y ≥ 0 it is the usual product, and
--      in general x ⊙ y = x⁺ · y⁺.
--
--   2. Every real is the difference of two non-negative reals,
--      x = x⁺ − x⁻, where x⁺ = max(x, 0) and x⁻ = max(−x, 0).  The
--      general product is obtained by expanding (x⁺ − x⁻)(y⁺ − y⁻):
--
--          x · y = (x⁺ ⊙ y⁺ + x⁻ ⊙ y⁻) − (x⁺ ⊙ y⁻ + x⁻ ⊙ y⁺).
--
--      The key lemma (`*-rep`) says that the same formula holds for ANY
--      decomposition x = a − b, y = c − d with a, b, c, d ≥ 0.  All the
--      ring laws then follow from the corresponding laws of ⊙ on
--      non-negative cuts and from the additive group structure of ℝ,
--      with no case analysis on signs.
--
-- Classical logic enters only through ≤-total / compare (above) and in
-- the proof that x = x⁺ − x⁻.  As explained in the header, the new
-- operations (_⁺, _⊙_, F) are opaque, to keep the type checker from
-- unfolding cuts.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- Auxiliary facts about ℚ

private
  -- Every rational is negative or non-negative.
  -- (Case analyses are done by helper functions that pattern match on
  -- the result of a comparison, rather than with `with`: abstracting
  -- an expression over ℚ out of the goal is expensive.)
  neg-or-nonneg : ∀ p → p <q 0ℚ ⊎ 0ℚ ≤q p
  neg-or-nonneg p = by-cases (Q.compare p 0ℚ)
    where
      by-cases : Q.Tri p 0ℚ → p <q 0ℚ ⊎ 0ℚ ≤q p
      by-cases (Q.tri< p<0) = inj₁ p<0
      by-cases (Q.tri≈ p≈0) = inj₂ (Q.≤-reflexive (Q.≈-sym p≈0))
      by-cases (Q.tri> 0<p) = inj₂ (Q.<⇒≤ 0<p)

  *-monoˡ-≤-nonneg : ∀ {r} → 0ℚ ≤q r → ∀ {p q} → p ≤q q → r *q p ≤q r *q q
  *-monoˡ-≤-nonneg {r} 0≤r {p} {q} p≤q =
    Q.≤-resp-≈ (Q.*-comm p r) (Q.*-comm q r) (Q.*-monoʳ-≤-nonneg 0≤r p≤q)

  -- Products of non-negative rationals are monotone.
  *-mono-≤ : ∀ {a a′ b b′} → 0ℚ ≤q a → a ≤q a′ → 0ℚ ≤q b → b ≤q b′ → a *q b ≤q a′ *q b′
  *-mono-≤ 0≤a a≤a′ 0≤b b≤b′ =
    Q.≤-trans (*-monoˡ-≤-nonneg 0≤a b≤b′) (Q.*-monoʳ-≤-nonneg (Q.≤-trans 0≤b b≤b′) a≤a′)

  *-mono-< : ∀ {a a′ b b′} → 0ℚ ≤q a → a <q a′ → 0ℚ ≤q b → b <q b′ → a *q b <q a′ *q b′
  *-mono-< 0≤a a<a′ 0≤b b<b′ =
    Q.≤-<-trans (*-monoˡ-≤-nonneg 0≤a (Q.<⇒≤ b<b′)) (Q.*-monoʳ-<-pos (Q.≤-<-trans 0≤b b<b′) a<a′)

  -- A non-negative times a non-positive number is non-positive.
  nonneg*nonpos : ∀ {a b} → 0ℚ ≤q a → b ≤q 0ℚ → a *q b ≤q 0ℚ
  nonneg*nonpos {a} 0≤a b≤0 = Q.≤-resp-≈ Q.≈-refl (Q.*-zeroʳ a) (*-monoˡ-≤-nonneg 0≤a b≤0)

  nonneg+nonneg : ∀ {a b} → 0ℚ ≤q a → 0ℚ ≤q b → 0ℚ ≤q a +q b
  nonneg+nonneg 0≤a 0≤b = Q.≤-resp-≈ (Q.+-identityˡ 0ℚ) Q.≈-refl (Q.+-mono-≤ 0≤a 0≤b)

  -- If u·e = 1 then (a·e)·u = a.
  cancel-inv : ∀ {u e} → u *q e ≈q 1ℚ → ∀ a → (a *q e) *q u ≈q a
  cancel-inv {u} {e} ue≈1 a = QR.begin
    (a *q e) *q u    QR.≈⟨ solveℚ #3 (λ a e u → (a ⊛ e) ⊛ u ≐ a ⊛ (u ⊛ e)) Q.≈-refl a e u ⟩
    a *q (u *q e)    QR.≈⟨ Q.*-cong (Q.≈-refl {a}) ue≈1 ⟩
    a *q 1ℚ          QR.≈⟨ Q.*-identityʳ a ⟩
    a                QR.∎

  cancel-inv′ : ∀ {u e} → u *q e ≈q 1ℚ → ∀ a → (a *q u) *q e ≈q a
  cancel-inv′ {u} {e} ue≈1 a =
    Q.≈-trans (solveℚ #3 (λ a e u → (a ⊛ u) ⊛ e ≐ (a ⊛ e) ⊛ u) Q.≈-refl a e u) (cancel-inv ue≈1 a)

  -- Shrinking a factor: if u > 0 and s < u·v, then s < u·v′ for some
  -- v′ < v (and v′ > 0 when s ≥ 0).  The inverse e of u is a parameter,
  -- so that no case analysis ever happens on the expression u⁻¹.
  shrink : ∀ {u e s v} → 0ℚ <q u → u *q e ≈q 1ℚ → s <q u *q v →
           Σ[ v′ ∈ ℚ ] (v′ <q v × s <q u *q v′ × (0ℚ ≤q s → 0ℚ <q v′))
  shrink {u} {e} {s} {v} 0<u ue≈1 s<uv =
    Q.mid (s *q e) v , proj₂ dens , s<uv′ , λ 0≤s → Q.≤-<-trans (Q.nonneg*nonneg 0≤s (Q.<⇒≤ 0<e)) (proj₁ dens)
    where
      0<e : 0ℚ <q e
      0<e = Q.pos-inverse 0<u ue≈1
      -- s·e < (u·v)·e = v
      se<v : s *q e <q v
      se<v = Q.<-resp-≈ Q.≈-refl
               (Q.≈-trans (Q.*-cong (Q.*-comm u v) (Q.≈-refl {e})) (cancel-inv′ ue≈1 v))
               (Q.*-monoʳ-<-pos 0<e s<uv)
      dens : s *q e <q Q.mid (s *q e) v × Q.mid (s *q e) v <q v
      dens = Q.density se<v
      s<uv′ : s <q u *q Q.mid (s *q e) v
      s<uv′ = Q.<-resp-≈ (cancel-inv ue≈1 s) (Q.*-comm (Q.mid (s *q e) v) u)
                (Q.*-monoʳ-<-pos 0<u (proj₁ dens))

  -- The same, with the inverse of u supplied.
  shrink′ : ∀ {u s v} → 0ℚ <q u → s <q u *q v →
            Σ[ v′ ∈ ℚ ] (v′ <q v × s <q u *q v′ × (0ℚ ≤q s → 0ℚ <q v′))
  shrink′ {u} 0<u = shrink 0<u (Q.*-inverseʳ u {Q.pos⇒≉0 0<u})

  -- Splitting a sum: if r < u + v then r < s + t with s < u and t < v.
  split : ∀ {r u v} → r <q u +q v → Σ[ s ∈ ℚ ] Σ[ t ∈ ℚ ] (s <q u × t <q v × r <q s +q t)
  split {r} {u} {v} r<u+v = s , Q.mid (r +q -q s) v , s<u , proj₂ dens₂ , r<s+t
    where
      m : ℚ
      m = Q.mid r (u +q v)
      dens₁ : r <q m × m <q u +q v
      dens₁ = Q.density r<u+v
      s : ℚ
      s = m +q -q v
      s<u : s <q u
      s<u = Q.<-resp-≈ Q.≈-refl (solveℚ #2 (λ u v → (u ⊕ v) ⊕ (⊝ v) ≐ u) Q.≈-refl u v)
              (Q.+-monoˡ-< (-q v) (proj₂ dens₁))
      r-s<v : r +q -q s <q v
      r-s<v = Q.<-resp-≈ Q.≈-refl (solveℚ #2 (λ m v → m ⊕ (⊝ (m ⊕ (⊝ v))) ≐ v) Q.≈-refl m v)
                (Q.+-monoˡ-< (-q s) (proj₁ dens₁))
      dens₂ : r +q -q s <q Q.mid (r +q -q s) v × Q.mid (r +q -q s) v <q v
      dens₂ = Q.density r-s<v
      r<s+t : r <q s +q Q.mid (r +q -q s) v
      r<s+t = Q.<-resp-≈ (solveℚ #2 (λ r s → s ⊕ (r ⊕ (⊝ s)) ≐ r) Q.≈-refl r s) Q.≈-refl
                (Q.+-monoʳ-< s (proj₁ dens₂))

------------------------------------------------------------------------
-- The additive group of ℝ, as an abelian group of the standard library
-- (to reuse its general lemmas), and a few rearrangements.

ℝ-+-abelianGroup : AbelianGroup (lsuc 0ℓ) 0ℓ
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

private
  module G = AbelianGroupProperties ℝ-+-abelianGroup
  module ≃R = SetoidReasoning (AbelianGroup.setoid ℝ-+-abelianGroup)

-- We write  x + - y  for the difference x − y (no separate operator is
-- defined: since the operations on cuts compute to records, keeping a
-- single head symbol makes unification cheap for the type checker).

-0≃0 : - 0ℝ ≃ 0ℝ
-0≃0 = G.ε⁻¹≈ε

neg-involutive : ∀ x → - (- x) ≃ x
neg-involutive = G.⁻¹-involutive

private
  -- (a + b) + (c + d) = (a + c) + (b + d)
  swap-mid : ∀ a b c d → (a + b) + (c + d) ≃ (a + c) + (b + d)
  swap-mid a b c d = ≃R.begin
    (a + b) + (c + d)     ≃R.≈⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d))     ≃R.≈⟨ +-cong (≃-refl {a}) (≃-sym (+-assoc b c d)) ⟩
    a + ((b + c) + d)     ≃R.≈⟨ +-cong (≃-refl {a}) (+-cong (+-comm b c) (≃-refl {d})) ⟩
    a + ((c + b) + d)     ≃R.≈⟨ +-cong (≃-refl {a}) (+-assoc c b d) ⟩
    a + (c + (b + d))     ≃R.≈⟨ ≃-sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d)     ≃R.∎

  -- (a + b) + (c + d) = (a + d) + (b + c)
  swap-out : ∀ a b c d → (a + b) + (c + d) ≃ (a + d) + (b + c)
  swap-out a b c d = ≃-trans (+-cong (≃-refl {a + b}) (+-comm c d)) (swap-mid a b d c)

  -- (a + b) + (c + d) = (a + c) + (d + b)
  swap-mid′ : ∀ a b c d → (a + b) + (c + d) ≃ (a + c) + (d + b)
  swap-mid′ a b c d = ≃-trans (swap-mid a b c d) (+-cong (≃-refl {a + c}) (+-comm b d))

  -- (u − v) + (v + w) = u + w
  sub-add-cancel : ∀ u v w → (u + - v) + (v + w) ≃ u + w
  sub-add-cancel u v w = ≃R.begin
    (u + - v) + (v + w)   ≃R.≈⟨ swap-out u (- v) v w ⟩
    (u + w) + (- v + v)   ≃R.≈⟨ +-cong (≃-refl {u + w}) (+-inverseˡ v) ⟩
    (u + w) + 0ℝ          ≃R.≈⟨ +-identityʳ (u + w) ⟩
    u + w                 ≃R.∎

-- Equality of differences: u − v = u′ − v′  ⇔  u + v′ = u′ + v.
sub-≃ : ∀ {u v u′ v′} → u + v′ ≃ u′ + v → u + - v ≃ u′ + - v′
sub-≃ {u} {v} {u′} {v′} eq = G.∙-cancelʳ (v + v′) (u + - v) (u′ + - v′) (≃R.begin
  (u + - v) + (v + v′)      ≃R.≈⟨ sub-add-cancel u v v′ ⟩
  u + v′                  ≃R.≈⟨ eq ⟩
  u′ + v                  ≃R.≈⟨ ≃-sym (sub-add-cancel u′ v′ v) ⟩
  (u′ + - v′) + (v′ + v)    ≃R.≈⟨ +-cong (≃-refl {u′ + - v′}) (+-comm v′ v) ⟩
  (u′ + - v′) + (v + v′)    ≃R.∎)

sub-≃⁻ : ∀ {u v u′ v′} → u + - v ≃ u′ + - v′ → u + v′ ≃ u′ + v
sub-≃⁻ {u} {v} {u′} {v′} eq = ≃R.begin
  u + v′                  ≃R.≈⟨ ≃-sym (sub-add-cancel u v v′) ⟩
  (u + - v) + (v + v′)      ≃R.≈⟨ +-cong eq (+-comm v v′) ⟩
  (u′ + - v′) + (v′ + v)    ≃R.≈⟨ sub-add-cancel u′ v′ v ⟩
  u′ + v                  ≃R.∎

-- (u − v) + (u′ − v′) = (u + u′) − (v + v′)
sub-+ : ∀ u v u′ v′ → (u + - v) + (u′ + - v′) ≃ (u + u′) + - (v + v′)
sub-+ u v u′ v′ = ≃-trans (swap-mid u (- v) u′ (- v′)) (+-cong (≃-refl {u + u′}) (G.⁻¹-∙-comm v v′))

-- −(u − v) = v − u
neg-sub : ∀ u v → - (u + - v) ≃ v + - u
neg-sub u v = ≃R.begin
  - (u + - v)             ≃R.≈⟨ ≃-sym (G.⁻¹-∙-comm u (- v)) ⟩
  - u + - (- v)           ≃R.≈⟨ +-cong (≃-refl { - u}) (neg-involutive v) ⟩
  - u + v                 ≃R.≈⟨ +-comm (- u) v ⟩
  v + - u                 ≃R.∎

sub-0 : ∀ u → u + - 0ℝ ≃ u
sub-0 u = ≃-trans (+-cong (≃-refl {u}) -0≃0) (+-identityʳ u)

sub-self : ∀ u → u + - u ≃ 0ℝ
sub-self = +-inverseʳ

------------------------------------------------------------------------
-- Auxiliary facts about cuts

-- Every cut has a positive rational outside it.
pos-bound : ∀ x → Σ[ s ∈ ℚ ] (0ℚ <q s × ¬ L x s)
pos-bound x = pick (proj₁ (bounded x)) (proj₂ (bounded x)) (Q.≤-total (proj₁ (bounded x)) 1ℚ)
  where
    -- the larger of s and 1
    pick : ∀ s → ¬ L x s → s ≤q 1ℚ ⊎ 1ℚ ≤q s → Σ[ s′ ∈ ℚ ] (0ℚ <q s′ × ¬ L x s′)
    pick s s∉x (inj₁ s≤1) = 1ℚ , Q.0<1 , ∉-up x s∉x s≤1
    pick s s∉x (inj₂ 1≤s) = s , Q.<-≤-trans Q.0<1 1≤s , s∉x

-- A positive real has a positive rational in its lower part.
pos-elem : ∀ {x} → 0ℝ < x → Σ[ w ∈ ℚ ] (0ℚ <q w × L x w)
pos-elem {x} (<ʳ w₀ w₀∉0 w₀∈x) =
  proj₁ (rounded x w₀∈x) , Q.≤-<-trans (Q.≮⇒≥ w₀∉0) (proj₁ (proj₂ (rounded x w₀∈x))) ,
  proj₂ (proj₂ (rounded x w₀∈x))

-- Sums of non-negative reals are non-negative.
nonneg-+ : ∀ {u v} → 0ℝ ≤ u → 0ℝ ≤ v → 0ℝ ≤ u + v
nonneg-+ {u} {v} 0≤u 0≤v =
  ≤-resp-≃ (+-identityˡ 0ℝ) ≃-refl (≤-trans (+-monoˡ-≤ 0ℝ 0≤u) (+-monoʳ-≤ u 0≤v))

-- Adding a non-negative real increases.
≤-+-nonnegʳ : ∀ {u v} → 0ℝ ≤ v → u ≤ u + v
≤-+-nonnegʳ {u} {v} 0≤v = ≤-resp-≃ (+-identityʳ u) ≃-refl (+-monoʳ-≤ u 0≤v)

≤-+-nonnegˡ : ∀ {u v} → 0ℝ ≤ u → v ≤ u + v
≤-+-nonnegˡ {u} {v} 0≤u = ≤-resp-≃ (+-identityˡ v) ≃-refl (+-monoˡ-≤ v 0≤u)

-- Negation reverses the strict order and the signs.
neg-nonpos : ∀ {x} → x ≤ 0ℝ → 0ℝ ≤ - x
neg-nonpos x≤0 = ≤-resp-≃ -0≃0 ≃-refl (neg-anti-≤ x≤0)

neg-nonneg : ∀ {x} → 0ℝ ≤ x → - x ≤ 0ℝ
neg-nonneg 0≤x = ≤-resp-≃ ≃-refl -0≃0 (neg-anti-≤ 0≤x)

neg-neg : ∀ {x} → x < 0ℝ → 0ℝ < - x
neg-neg {x} x<0 = ≰⇒> λ -x≤0 → <⇒≱ x<0 (≤-resp-≃ ≃-refl (neg-involutive x) (neg-nonpos -x≤0))

0≤1 : 0ℝ ≤ 1ℝ
0≤1 = ι-mono-≤ (Q.<⇒≤ Q.0<1)

------------------------------------------------------------------------
-- The positive part  x⁺ = max(x, 0) = x ∪ { p | p < 0 }.

infix 10 _⁺ _⁻

opaque
  _⁺ : ℝ → ℝ
  x ⁺ = record
    { L         = λ p → L x p ⊎ p <q 0ℚ
    ; L-resp    = λ { p≈q (inj₁ p∈x) → inj₁ (L-resp x p≈q p∈x)
                    ; p≈q (inj₂ p<0) → inj₂ (Q.<-resp-≈ p≈q Q.≈-refl p<0) }
    ; inhabited = proj₁ (inhabited x) , inj₁ (proj₂ (inhabited x))
    ; bounded   = proj₁ (pos-bound x) ,
                  λ { (inj₁ s∈x) → proj₂ (proj₂ (pos-bound x)) s∈x
                    ; (inj₂ s<0) → Q.<-irrefl (Q.<-trans s<0 (proj₁ (proj₂ (pos-bound x)))) }
    ; down      = λ { (inj₁ q∈x) p<q → inj₁ (down x q∈x p<q)
                    ; (inj₂ q<0) p<q → inj₂ (Q.<-trans p<q q<0) }
    ; rounded   = λ { (inj₁ p∈x) → proj₁ (rounded x p∈x) , proj₁ (proj₂ (rounded x p∈x)) ,
                                   inj₁ (proj₂ (proj₂ (rounded x p∈x)))
                    ; {p} (inj₂ p<0) → Q.mid p 0ℚ , proj₁ (Q.density p<0) , inj₂ (proj₂ (Q.density p<0)) }
    }

  ⁺-nonneg : ∀ x → 0ℝ ≤ x ⁺
  ⁺-nonneg x = ≤ʳ inj₂

  -- If x ≥ 0 then x⁺ = x; if x ≤ 0 then x⁺ = 0.
  ⁺-of-nonneg : ∀ {x} → 0ℝ ≤ x → x ⁺ ≃ x
  ⁺-of-nonneg {x} 0≤x = ≃ʳ (≤ʳ λ { (inj₁ p∈x) → p∈x ; (inj₂ p<0) → ⊆ 0≤x p<0 }) (≤ʳ inj₁)

  ⁺-of-nonpos : ∀ {x} → x ≤ 0ℝ → x ⁺ ≃ 0ℝ
  ⁺-of-nonpos {x} x≤0 = ≃ʳ (≤ʳ λ { (inj₁ p∈x) → ⊆ x≤0 p∈x ; (inj₂ p<0) → p<0 }) (≤ʳ inj₂)

-- The negative part  x⁻ = max(−x, 0).
_⁻ : ℝ → ℝ
x ⁻ = (- x) ⁺

⁻-nonneg : ∀ x → 0ℝ ≤ x ⁻
⁻-nonneg x = ⁺-nonneg (- x)

-- Every real is the difference of its positive and negative parts.
⁺-⁻ : ∀ x → x ≃ x ⁺ + - (x ⁻)
⁺-⁻ x = by-cases (≤-total 0ℝ x)
  where
    by-cases : 0ℝ ≤ x ⊎ x ≤ 0ℝ → x ≃ x ⁺ + - (x ⁻)
    by-cases (inj₁ 0≤x) = ≃-sym (≃R.begin
      x ⁺ + - ((- x) ⁺)     ≃R.≈⟨ +-cong (⁺-of-nonneg 0≤x) (-‿cong (⁺-of-nonpos (neg-nonneg 0≤x))) ⟩
      x + - 0ℝ              ≃R.≈⟨ sub-0 x ⟩
      x                     ≃R.∎)
    by-cases (inj₂ x≤0) = ≃-sym (≃R.begin
      x ⁺ + - ((- x) ⁺)     ≃R.≈⟨ +-cong (⁺-of-nonpos x≤0) (-‿cong (⁺-of-nonneg (neg-nonpos x≤0))) ⟩
      0ℝ + - (- x)          ≃R.≈⟨ +-identityˡ (- (- x)) ⟩
      - (- x)               ≃R.≈⟨ neg-involutive x ⟩
      x                     ≃R.∎)

------------------------------------------------------------------------
-- The product of non-negative parts (Rudin's product of positive cuts):
--
--   x ⊙ y = { p | p < 0 }  ∪  { p | p < a·b for some a ∈ x, b ∈ y, a ≥ 0, b ≥ 0 }.

-- The elements of the second kind, with their witnesses.
record Prod (x y : ℝ) (p : ℚ) : Set where
  constructor prod
  field
    a b  : ℚ
    a≥0  : 0ℚ ≤q a
    a∈x  : L x a
    b≥0  : 0ℚ ≤q b
    b∈y  : L y b
    p<ab : p <q a *q b

infixl 7 _⊙_

opaque
  _⊙_ : ℝ → ℝ → ℝ
  x ⊙ y = record
    { L         = λ p → p <q 0ℚ ⊎ Prod x y p
    ; L-resp    = λ { p≈q (inj₁ p<0) → inj₁ (Q.<-resp-≈ p≈q Q.≈-refl p<0)
                    ; p≈q (inj₂ (prod a b a≥0 a∈x b≥0 b∈y p<ab)) →
                        inj₂ (prod a b a≥0 a∈x b≥0 b∈y (Q.<-resp-≈ p≈q Q.≈-refl p<ab)) }
    ; inhabited = 0ℚ -q 1ℚ , inj₁ (Q.below 0ℚ)
    ; bounded   = s *q t , λ
        { (inj₁ st<0) → Q.<-irrefl (Q.<-trans st<0 (Q.pos*pos 0<s 0<t))
        ; (inj₂ (prod a b a≥0 a∈x b≥0 b∈y st<ab)) →
            Q.<-irrefl (Q.<-trans st<ab (*-mono-< a≥0 (below x a∈x s∉x) b≥0 (below y b∈y t∉y))) }
    ; down      = λ { (inj₁ q<0) p<q → inj₁ (Q.<-trans p<q q<0)
                    ; (inj₂ (prod a b a≥0 a∈x b≥0 b∈y q<ab)) p<q →
                        inj₂ (prod a b a≥0 a∈x b≥0 b∈y (Q.<-trans p<q q<ab)) }
    ; rounded   = λ
        { {p} (inj₁ p<0) → Q.mid p 0ℚ , proj₁ (Q.density p<0) , inj₁ (proj₂ (Q.density p<0))
        ; {p} (inj₂ (prod a b a≥0 a∈x b≥0 b∈y p<ab)) →
            Q.mid p (a *q b) , proj₁ (Q.density p<ab) ,
            inj₂ (prod a b a≥0 a∈x b≥0 b∈y (proj₂ (Q.density p<ab))) }
    }
    where
      -- positive rationals s ∉ x and t ∉ y: then s·t ∉ x ⊙ y
      s t : ℚ
      s = proj₁ (pos-bound x)
      t = proj₁ (pos-bound y)
      0<s : 0ℚ <q s
      0<s = proj₁ (proj₂ (pos-bound x))
      0<t : 0ℚ <q t
      0<t = proj₁ (proj₂ (pos-bound y))
      s∉x : ¬ L x s
      s∉x = proj₂ (proj₂ (pos-bound x))
      t∉y : ¬ L y t
      t∉y = proj₂ (proj₂ (pos-bound y))

  -- x ⊙ y always contains the negative rationals.
  ⊙-nonneg : ∀ x y → 0ℝ ≤ x ⊙ y
  ⊙-nonneg x y = ≤ʳ inj₁

  -- If a ≥ 0 is in x and b is in y (of any sign), every s < a·b is in x ⊙ y.
  prod∈ : ∀ {x y a b s} → 0ℚ ≤q a → L x a → L y b → s <q a *q b → L (x ⊙ y) s
  prod∈ {x} {y} {a} {b} {s} a≥0 a∈x b∈y s<ab = by-cases (neg-or-nonneg b)
    where
      by-cases : b <q 0ℚ ⊎ 0ℚ ≤q b → L (x ⊙ y) s
      by-cases (inj₁ b<0) = inj₁ (Q.<-≤-trans s<ab (nonneg*nonpos a≥0 (Q.<⇒≤ b<0)))
      by-cases (inj₂ b≥0) = inj₂ (prod a b a≥0 a∈x b≥0 b∈y s<ab)

  -- Monotonicity and commutativity.
  ⊙-mono-≤ : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → x ⊙ y ≤ x′ ⊙ y′
  ⊙-mono-≤ (≤ʳ f) (≤ʳ g) = ≤ʳ λ
    { (inj₁ p<0) → inj₁ p<0
    ; (inj₂ (prod a b a≥0 a∈x b≥0 b∈y p<ab)) → inj₂ (prod a b a≥0 (f a∈x) b≥0 (g b∈y) p<ab) }

  ⊙-comm-≤ : ∀ x y → x ⊙ y ≤ y ⊙ x
  ⊙-comm-≤ x y = ≤ʳ λ
    { (inj₁ p<0) → inj₁ p<0
    ; (inj₂ (prod a b a≥0 a∈x b≥0 b∈y p<ab)) →
        inj₂ (prod b a b≥0 b∈y a≥0 a∈x (Q.<-resp-≈ Q.≈-refl (Q.*-comm a b) p<ab)) }

  -- Associativity, one inclusion: if p < s·c with s < a·b, then
  -- p < a·(b·c), and b·c < b′·c′ for b′ ∈ y, c′ ∈ z just above b and c.
  ⊙-assoc-≤ : ∀ x y z → (x ⊙ y) ⊙ z ≤ x ⊙ (y ⊙ z)
  ⊙-assoc-≤ x y z = ≤ʳ to
    where
      inner : ∀ {p s c} → 0ℚ ≤q s → L (x ⊙ y) s → 0ℚ ≤q c → L z c → p <q s *q c → L (x ⊙ (y ⊙ z)) p
      inner s≥0 (inj₁ s<0) _ _ _ = ⊥-elim (Q.<-irrefl (Q.≤-<-trans s≥0 s<0))
      inner {p} {s} {c} s≥0 (inj₂ (prod a b a≥0 a∈x b≥0 b∈y s<ab)) c≥0 c∈z p<sc =
        inj₂ (prod a (b *q c) a≥0 a∈x (Q.nonneg*nonneg b≥0 c≥0)
                (inj₂ (prod b′ c′ (Q.≤-trans b≥0 (Q.<⇒≤ b<b′)) b′∈y (Q.≤-trans c≥0 (Q.<⇒≤ c<c′)) c′∈z
                             (*-mono-< b≥0 b<b′ c≥0 c<c′)))
                p<a[bc])
        where
          b′ c′ : ℚ
          b′ = proj₁ (rounded y b∈y)
          c′ = proj₁ (rounded z c∈z)
          b<b′ : b <q b′
          b<b′ = proj₁ (proj₂ (rounded y b∈y))
          b′∈y : L y b′
          b′∈y = proj₂ (proj₂ (rounded y b∈y))
          c<c′ : c <q c′
          c<c′ = proj₁ (proj₂ (rounded z c∈z))
          c′∈z : L z c′
          c′∈z = proj₂ (proj₂ (rounded z c∈z))
          p<a[bc] : p <q a *q (b *q c)
          p<a[bc] = Q.<-resp-≈ Q.≈-refl (Q.*-assoc a b c)
                      (Q.<-≤-trans p<sc (Q.*-monoʳ-≤-nonneg c≥0 (Q.<⇒≤ s<ab)))
      to : ∀ {p} → L ((x ⊙ y) ⊙ z) p → L (x ⊙ (y ⊙ z)) p
      to (inj₁ p<0) = inj₁ p<0
      to (inj₂ (prod s c s≥0 s∈xy c≥0 c∈z p<sc)) = inner s≥0 s∈xy c≥0 c∈z p<sc

  -- 0 is absorbing: 0 has no non-negative elements.
  ⊙-zeroˡ : ∀ x → 0ℝ ⊙ x ≃ 0ℝ
  ⊙-zeroˡ x = ≃ʳ (≤ʳ λ { (inj₁ p<0) → p<0
                       ; (inj₂ (prod a b a≥0 a<0 b≥0 b∈x p<ab)) → ⊥-elim (Q.<-irrefl (Q.≤-<-trans a≥0 a<0)) })
                 (≤ʳ inj₁)

  -- 1 is the identity on non-negative reals.  For p ∈ x with p ≥ 0 take
  -- r ∈ x with p < r, and v < 1 with p < v·r.
  ⊙-identityˡ : ∀ {x} → 0ℝ ≤ x → 1ℝ ⊙ x ≃ x
  ⊙-identityˡ {x} 0≤x = ≃ʳ (≤ʳ to) (≤ʳ from)
    where
      to : ∀ {p} → L (1ℝ ⊙ x) p → L x p
      to (inj₁ p<0) = ⊆ 0≤x p<0
      to {p} (inj₂ (prod a b a≥0 a<1 b≥0 b∈x p<ab)) =
        down x b∈x (Q.<-≤-trans p<ab (Q.≤-resp-≈ Q.≈-refl (Q.*-identityˡ b)
                                       (Q.*-monoʳ-≤-nonneg b≥0 (Q.<⇒≤ a<1))))
      finish : ∀ {p r} → 0ℚ ≤q p → 0ℚ <q r → L x r →
               Σ[ v ∈ ℚ ] (v <q 1ℚ × p <q r *q v × (0ℚ ≤q p → 0ℚ <q v)) → L (1ℝ ⊙ x) p
      finish {p} {r} p≥0 0<r r∈x (v , v<1 , p<rv , v>0) =
        inj₂ (prod v r (Q.<⇒≤ (v>0 p≥0)) v<1 (Q.<⇒≤ 0<r) r∈x (Q.<-resp-≈ Q.≈-refl (Q.*-comm r v) p<rv))
      nonneg-case : ∀ {p} → 0ℚ ≤q p → L x p → L (1ℝ ⊙ x) p
      nonneg-case {p} p≥0 p∈x = finish p≥0 0<r r∈x (shrink′ 0<r (Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.*-identityʳ r)) p<r))
        where
          r : ℚ
          r = proj₁ (rounded x p∈x)
          p<r : p <q r
          p<r = proj₁ (proj₂ (rounded x p∈x))
          r∈x : L x r
          r∈x = proj₂ (proj₂ (rounded x p∈x))
          0<r : 0ℚ <q r
          0<r = Q.≤-<-trans p≥0 p<r
      by-cases : ∀ {p} → L x p → p <q 0ℚ ⊎ 0ℚ ≤q p → L (1ℝ ⊙ x) p
      by-cases p∈x (inj₁ p<0) = inj₁ p<0
      by-cases p∈x (inj₂ p≥0) = nonneg-case p≥0 p∈x
      from : ∀ {p} → L x p → L (1ℝ ⊙ x) p
      from {p} p∈x = by-cases p∈x (neg-or-nonneg p)

  -- Distributivity over sums of non-negative reals.
  ⊙-distribˡ : ∀ x {y z} → 0ℝ ≤ y → 0ℝ ≤ z → x ⊙ (y + z) ≃ x ⊙ y + x ⊙ z
  ⊙-distribˡ x {y} {z} 0≤y 0≤z = ≃ʳ (≤ʳ to) (≤ʳ from)
    where
      -- p < a·w ≤ a·(b + c) = a·b + a·c: split p between a·b and a·c.
      to : ∀ {p} → L (x ⊙ (y + z)) p → L (x ⊙ y + x ⊙ z) p
      to (inj₁ p<0) = ⊆ (nonneg-+ (⊙-nonneg x y) (⊙-nonneg x z)) p<0
      to {p} (inj₂ (prod a w a≥0 a∈x w≥0 (b , c , b∈y , c∈z , w<b+c) p<aw)) =
        pieces (split p<ab+ac)
        where
          p<ab+ac : p <q a *q b +q a *q c
          p<ab+ac = Q.<-resp-≈ Q.≈-refl (Q.*-distribˡ-+ a b c)
                      (Q.<-≤-trans p<aw (*-monoˡ-≤-nonneg a≥0 (Q.<⇒≤ w<b+c)))
          pieces : Σ[ s ∈ ℚ ] Σ[ t ∈ ℚ ] (s <q a *q b × t <q a *q c × p <q s +q t) → L (x ⊙ y + x ⊙ z) p
          pieces (s , t , s<ab , t<ac , p<s+t) = s , t , prod∈ a≥0 a∈x b∈y s<ab , prod∈ a≥0 a∈x c∈z t<ac , p<s+t
      -- the main case: p < a·b + a′·c ≤ A·(b + c) with A = max(a, a′)
      main : ∀ {p a b a′ c} → 0ℚ ≤q b → L y b → 0ℚ ≤q c → L z c → p <q a *q b +q a′ *q c →
             ∀ A → 0ℚ ≤q A → L x A → a ≤q A → a′ ≤q A → L (x ⊙ (y + z)) p
      main {p} {a} {b} {a′} {c} b≥0 b∈y c≥0 c∈z lt A A≥0 A∈x a≤A a′≤A =
        inj₂ (prod A (b +q c) A≥0 A∈x (nonneg+nonneg b≥0 c≥0)
                (proj₁ (rounded y b∈y) , c , proj₂ (proj₂ (rounded y b∈y)) , c∈z ,
                 Q.+-monoˡ-< c (proj₁ (proj₂ (rounded y b∈y))))
                (Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.*-distribˡ-+ A b c))
                  (Q.<-≤-trans lt (Q.+-mono-≤ (Q.*-monoʳ-≤-nonneg b≥0 a≤A) (Q.*-monoʳ-≤-nonneg c≥0 a′≤A)))))
      max-case : ∀ {p a b a′ c} → 0ℚ ≤q a → L x a → 0ℚ ≤q b → L y b → 0ℚ ≤q a′ → L x a′ → 0ℚ ≤q c → L z c →
                 p <q a *q b +q a′ *q c → a ≤q a′ ⊎ a′ ≤q a → L (x ⊙ (y + z)) p
      max-case {a = a} {a′ = a′} a≥0 a∈x b≥0 b∈y a′≥0 a′∈x c≥0 c∈z lt (inj₁ a≤a′) =
        main b≥0 b∈y c≥0 c∈z lt a′ a′≥0 a′∈x a≤a′ Q.≤-refl
      max-case {a = a} {a′ = a′} a≥0 a∈x b≥0 b∈y a′≥0 a′∈x c≥0 c∈z lt (inj₂ a′≤a) =
        main b≥0 b∈y c≥0 c∈z lt a a≥0 a∈x Q.≤-refl a′≤a
      both : ∀ {p s t} → L (x ⊙ y) s → L (x ⊙ z) t → p <q s +q t → L (x ⊙ (y + z)) p
      both {p} {s} {t} (inj₁ s<0) (inj₁ t<0) lt =
        inj₁ (Q.<-trans lt (Q.<-resp-≈ Q.≈-refl (Q.+-identityˡ 0ℚ) (+-mono-< s<0 t<0)))
      both {p} {s} {t} (inj₁ s<0) (inj₂ (prod a c a≥0 a∈x c≥0 c∈z t<ac)) lt =
        inj₂ (prod a c a≥0 a∈x c≥0 (⊆ (≤-+-nonnegˡ {y} {z} 0≤y) c∈z)
                (Q.<-trans (Q.<-trans lt (Q.<-resp-≈ Q.≈-refl (Q.+-identityˡ t) (Q.+-monoˡ-< t s<0))) t<ac))
      both {p} {s} {t} (inj₂ (prod a b a≥0 a∈x b≥0 b∈y s<ab)) (inj₁ t<0) lt =
        inj₂ (prod a b a≥0 a∈x b≥0 (⊆ (≤-+-nonnegʳ {y} {z} 0≤z) b∈y)
                (Q.<-trans (Q.<-trans lt (Q.<-resp-≈ Q.≈-refl (Q.+-identityʳ s) (Q.+-monoʳ-< s t<0))) s<ab))
      both {p} {s} {t} (inj₂ (prod a b a≥0 a∈x b≥0 b∈y s<ab)) (inj₂ (prod a′ c a′≥0 a′∈x c≥0 c∈z t<a′c)) lt =
        max-case a≥0 a∈x b≥0 b∈y a′≥0 a′∈x c≥0 c∈z (Q.<-trans lt (+-mono-< s<ab t<a′c)) (Q.≤-total a a′)
      from : ∀ {p} → L (x ⊙ y + x ⊙ z) p → L (x ⊙ (y + z)) p
      from (s , t , s∈ , t∈ , p<s+t) = both s∈ t∈ p<s+t

  -- Positive times positive is positive.
  ⊙-pos : ∀ {x y} → 0ℝ < x → 0ℝ < y → 0ℝ < x ⊙ y
  ⊙-pos {x} {y} 0<x 0<y = <ʳ 0ℚ Q.<-irrefl
    (inj₂ (prod a b (Q.<⇒≤ 0<a) a∈x (Q.<⇒≤ 0<b) b∈y (Q.pos*pos 0<a 0<b)))
    where
      a b : ℚ
      a = proj₁ (pos-elem 0<x)
      b = proj₁ (pos-elem 0<y)
      0<a : 0ℚ <q a
      0<a = proj₁ (proj₂ (pos-elem 0<x))
      0<b : 0ℚ <q b
      0<b = proj₁ (proj₂ (pos-elem 0<y))
      a∈x : L x a
      a∈x = proj₂ (proj₂ (pos-elem 0<x))
      b∈y : L y b
      b∈y = proj₂ (proj₂ (pos-elem 0<y))

  -- The embedding of ℚ: for p, q ≥ 0, ι p ⊙ ι q = ι (p·q).  For
  -- 0 ≤ r < p·q, shrink first p and then q, keeping r below the product.
  ι-⊙ : ∀ {p q} → 0ℚ ≤q p → 0ℚ ≤q q → ι p ⊙ ι q ≃ ι (p *q q)
  ι-⊙ {p} {q} 0≤p 0≤q = ≃ʳ (≤ʳ to) (≤ʳ from)
    where
      to : ∀ {r} → L (ι p ⊙ ι q) r → r <q p *q q
      to (inj₁ r<0) = Q.<-≤-trans r<0 (Q.nonneg*nonneg 0≤p 0≤q)
      to (inj₂ (prod a b a≥0 a<p b≥0 b<q r<ab)) = Q.<-trans r<ab (*-mono-< a≥0 a<p b≥0 b<q)
      -- a factor of a product above r ≥ 0 is positive
      pos-factor : ∀ {r} → 0ℚ ≤q r → r <q p *q q → Q.Tri 0ℚ q → 0ℚ <q q
      pos-factor r≥0 r<pq (Q.tri< 0<q) = 0<q
      pos-factor r≥0 r<pq (Q.tri≈ 0≈q) =
        ⊥-elim (Q.<-irrefl (Q.≤-<-trans r≥0 (Q.<-≤-trans r<pq (nonneg*nonpos 0≤p (Q.≤-reflexive (Q.≈-sym 0≈q))))))
      pos-factor r≥0 r<pq (Q.tri> q<0) =
        ⊥-elim (Q.<-irrefl (Q.≤-<-trans r≥0 (Q.<-≤-trans r<pq (nonneg*nonpos 0≤p (Q.<⇒≤ q<0)))))
      second : ∀ {r a} → 0ℚ ≤q r → a <q p → 0ℚ <q a →
               Σ[ b ∈ ℚ ] (b <q q × r <q a *q b × (0ℚ ≤q r → 0ℚ <q b)) → L (ι p ⊙ ι q) r
      second {r} {a} r≥0 a<p 0<a (b , b<q , r<ab , b>0) =
        inj₂ (prod a b (Q.<⇒≤ 0<a) a<p (Q.<⇒≤ (b>0 r≥0)) b<q r<ab)
      first : ∀ {r} → 0ℚ ≤q r → Σ[ a ∈ ℚ ] (a <q p × r <q q *q a × (0ℚ ≤q r → 0ℚ <q a)) → L (ι p ⊙ ι q) r
      first {r} r≥0 (a , a<p , r<qa , a>0) =
        second r≥0 a<p (a>0 r≥0) (shrink′ (a>0 r≥0) (Q.<-resp-≈ Q.≈-refl (Q.*-comm q a) r<qa))
      nonneg-case : ∀ {r} → 0ℚ ≤q r → r <q p *q q → L (ι p ⊙ ι q) r
      nonneg-case {r} r≥0 r<pq =
        first r≥0 (shrink′ (pos-factor r≥0 r<pq (Q.compare 0ℚ q)) (Q.<-resp-≈ Q.≈-refl (Q.*-comm p q) r<pq))
      by-cases : ∀ {r} → r <q p *q q → r <q 0ℚ ⊎ 0ℚ ≤q r → L (ι p ⊙ ι q) r
      by-cases r<pq (inj₁ r<0) = inj₁ r<0
      by-cases r<pq (inj₂ r≥0) = nonneg-case r≥0 r<pq
      from : ∀ {r} → r <q p *q q → L (ι p ⊙ ι q) r
      from {r} r<pq = by-cases r<pq (neg-or-nonneg r)

------------------------------------------------------------------------
-- Consequences for ⊙ that do not look inside the cuts.

⊙-comm : ∀ x y → x ⊙ y ≃ y ⊙ x
⊙-comm x y = ≃ʳ (⊙-comm-≤ x y) (⊙-comm-≤ y x)

⊙-cong : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x ⊙ y ≃ x′ ⊙ y′
⊙-cong (≃ʳ a b) (≃ʳ c d) = ≃ʳ (⊙-mono-≤ a c) (⊙-mono-≤ b d)

⊙-assoc : ∀ x y z → (x ⊙ y) ⊙ z ≃ x ⊙ (y ⊙ z)
⊙-assoc x y z = ≃ʳ (⊙-assoc-≤ x y z) back
  where
    -- x(yz) = (zy)x ≤ z(yx) = (xy)z
    back : x ⊙ (y ⊙ z) ≤ (x ⊙ y) ⊙ z
    back = ≤-resp-≃ (≃-trans (⊙-comm (z ⊙ y) x) (⊙-cong (≃-refl {x}) (⊙-comm z y)))
                    (≃-trans (⊙-comm z (y ⊙ x)) (⊙-cong (⊙-comm y x) (≃-refl {z})))
                    (⊙-assoc-≤ z y x)

⊙-zeroʳ : ∀ x → x ⊙ 0ℝ ≃ 0ℝ
⊙-zeroʳ x = ≃-trans (⊙-comm x 0ℝ) (⊙-zeroˡ x)

⊙-distribʳ : ∀ {x y} → 0ℝ ≤ x → 0ℝ ≤ y → ∀ z → (x + y) ⊙ z ≃ x ⊙ z + y ⊙ z
⊙-distribʳ {x} {y} 0≤x 0≤y z = ≃R.begin
  (x + y) ⊙ z         ≃R.≈⟨ ⊙-comm (x + y) z ⟩
  z ⊙ (x + y)         ≃R.≈⟨ ⊙-distribˡ z 0≤x 0≤y ⟩
  z ⊙ x + z ⊙ y       ≃R.≈⟨ +-cong (⊙-comm z x) (⊙-comm z y) ⟩
  x ⊙ z + y ⊙ z       ≃R.∎

------------------------------------------------------------------------
-- The inverse of a positive real (Rudin):
--
--   x⁻¹ = { p | p·s < 1 for some rational s > 0 with s ∉ x },
--
-- i.e. the rationals below 1/s for some s above x.

record Recip (x : ℝ) (p : ℚ) : Set where
  constructor recip
  field
    s    : ℚ
    s>0  : 0ℚ <q s
    s∉x  : ¬ L x s
    ps<1 : p *q s <q 1ℚ

private
  -- If p·s < 1 (s > 0, s·e = 1) then also p′·s < 1 for some p′ > p.
  raise : ∀ {p s e} → 0ℚ <q s → s *q e ≈q 1ℚ → p *q s <q 1ℚ → Σ[ p′ ∈ ℚ ] (p <q p′ × p′ *q s <q 1ℚ)
  raise {p} {s} {e} 0<s se≈1 ps<1 =
    Q.mid p e , proj₁ dens ,
    Q.<-resp-≈ Q.≈-refl es≈1 (Q.*-monoʳ-<-pos 0<s (proj₂ dens))
    where
      es≈1 : e *q s ≈q 1ℚ
      es≈1 = Q.≈-trans (Q.*-comm e s) se≈1
      p<e : p <q e
      p<e = Q.*-cancelʳ-<-pos 0<s (Q.<-resp-≈ Q.≈-refl (Q.≈-sym es≈1) ps<1)
      dens : p <q Q.mid p e × Q.mid p e <q e
      dens = Q.density p<e

  -- If w ∈ x (w > 0, w·e = 1) then e ∉ x⁻¹: e·s > e·w = 1 for s ∉ x.
  no-recip : ∀ {x w e} → 0ℚ <q w → w *q e ≈q 1ℚ → L x w → ¬ Recip x e
  no-recip {x} {w} {e} 0<w we≈1 w∈x (recip s 0<s s∉x es<1) =
    Q.<-irrefl (Q.<-trans (Q.<-resp-≈ (Q.≈-trans (Q.*-comm e w) we≈1) Q.≈-refl
                                       (Q.*-monoˡ-<-pos (Q.pos-inverse 0<w we≈1) (below x w∈x s∉x)))
                          es<1)

opaque
  unfolding _⊙_

  inv⁺ : (x : ℝ) → 0ℝ < x → ℝ
  inv⁺ x 0<x = record
    { L         = Recip x
    ; L-resp    = λ { p≈q (recip s 0<s s∉x ps<1) →
                      recip s 0<s s∉x (Q.<-resp-≈ (Q.*-cong p≈q (Q.≈-refl {s})) Q.≈-refl ps<1) }
    ; inhabited = 0ℚ , recip s₀ 0<s₀ s₀∉x (Q.<-resp-≈ (Q.≈-sym (Q.*-zeroˡ s₀)) Q.≈-refl Q.0<1)
    ; bounded   = _⁻¹ʷ , no-recip 0<w (Q.*-inverseʳ w {Q.pos⇒≉0 0<w}) w∈x
    ; down      = λ { (recip s 0<s s∉x qs<1) p<q → recip s 0<s s∉x (Q.<-trans (Q.*-monoʳ-<-pos 0<s p<q) qs<1) }
    ; rounded   = λ { (recip s 0<s s∉x ps<1) →
                      proj₁ (raise 0<s (Q.*-inverseʳ s {Q.pos⇒≉0 0<s}) ps<1) ,
                      proj₁ (proj₂ (raise 0<s (Q.*-inverseʳ s {Q.pos⇒≉0 0<s}) ps<1)) ,
                      recip s 0<s s∉x (proj₂ (proj₂ (raise 0<s (Q.*-inverseʳ s {Q.pos⇒≉0 0<s}) ps<1))) }
    }
    where
      s₀ : ℚ
      s₀ = proj₁ (pos-bound x)
      0<s₀ : 0ℚ <q s₀
      0<s₀ = proj₁ (proj₂ (pos-bound x))
      s₀∉x : ¬ L x s₀
      s₀∉x = proj₂ (proj₂ (pos-bound x))
      -- a positive w ∈ x; its inverse is above x⁻¹
      w : ℚ
      w = proj₁ (pos-elem 0<x)
      0<w : 0ℚ <q w
      0<w = proj₁ (proj₂ (pos-elem 0<x))
      w∈x : L x w
      w∈x = proj₂ (proj₂ (pos-elem 0<x))
      _⁻¹ʷ : ℚ
      _⁻¹ʷ = Q._⁻¹ w {Q.pos⇒≉0 0<w}

  inv⁺-pos : ∀ x (0<x : 0ℝ < x) → 0ℝ < inv⁺ x 0<x
  inv⁺-pos x 0<x = <ʳ 0ℚ Q.<-irrefl
    (recip (proj₁ (pos-bound x)) (proj₁ (proj₂ (pos-bound x))) (proj₂ (proj₂ (pos-bound x)))
           (Q.<-resp-≈ (Q.≈-sym (Q.*-zeroˡ (proj₁ (pos-bound x)))) Q.≈-refl Q.0<1))

  -- x ⊙ x⁻¹ = 1.
  --   ⊆ : a < s for a ∈ x and s ∉ x, so a·b ≤ s·b < 1.
  --   ⊇ : for 0 ≤ p < 1 pick m with p < m < 1, w₀ > 0 in x, and (by
  --       `approx`) a′ ≥ w₀ in x with s = a′ + δ ∉ x, δ = w₀·(m − p).
  --       Then p·s < a′·m, and b = m/s ∈ x⁻¹ satisfies p < a′·b.
  ⊙-inverse : ∀ x (0<x : 0ℝ < x) → x ⊙ inv⁺ x 0<x ≃ 1ℝ
  ⊙-inverse x 0<x = ≃ʳ (≤ʳ to) (≤ʳ from)
    where
      to : ∀ {p} → L (x ⊙ inv⁺ x 0<x) p → p <q 1ℚ
      to (inj₁ p<0) = Q.<-trans p<0 Q.0<1
      to {p} (inj₂ (prod a b a≥0 a∈x b≥0 (recip s 0<s s∉x bs<1) p<ab)) =
        Q.<-trans (Q.<-≤-trans p<ab (Q.≤-trans (Q.*-monoʳ-≤-nonneg b≥0 (Q.<⇒≤ (below x a∈x s∉x)))
                                               (Q.≤-reflexive (Q.*-comm s b))))
                  bs<1
      w₀ : ℚ
      w₀ = proj₁ (pos-elem 0<x)
      0<w₀ : 0ℚ <q w₀
      0<w₀ = proj₁ (proj₂ (pos-elem 0<x))
      w₀∈x : L x w₀
      w₀∈x = proj₂ (proj₂ (pos-elem 0<x))
      -- the final step, for a given inverse e of s = a′ + δ
      finish : ∀ {p m a′ e} → 0ℚ ≤q p → p <q m → m <q 1ℚ → w₀ ≤q a′ → L x a′ →
               ¬ L x (a′ +q w₀ *q (m +q -q p)) → (a′ +q w₀ *q (m +q -q p)) *q e ≈q 1ℚ →
               L (x ⊙ inv⁺ x 0<x) p
      finish {p} {m} {a′} {e} p≥0 p<m m<1 w₀≤a′ a′∈x s∉x se≈1 =
        inj₂ (prod a′ (e *q m) (Q.<⇒≤ 0<a′) a′∈x b≥0 (recip s 0<s s∉x bs<1) p<a′b)
        where
          δ s : ℚ
          δ = w₀ *q (m +q -q p)
          s = a′ +q δ
          0<m-p : 0ℚ <q m +q -q p
          0<m-p = Q.<-resp-≈ (Q.+-inverseʳ p) Q.≈-refl (Q.+-monoˡ-< (-q p) p<m)
          0<δ : 0ℚ <q δ
          0<δ = Q.pos*pos 0<w₀ 0<m-p
          0<a′ : 0ℚ <q a′
          0<a′ = Q.<-≤-trans 0<w₀ w₀≤a′
          0<s : 0ℚ <q s
          0<s = Q.<-trans 0<a′ (Q.<+pos 0<δ a′)
          0<e : 0ℚ <q e
          0<e = Q.pos-inverse 0<s se≈1
          b≥0 : 0ℚ ≤q e *q m
          b≥0 = Q.nonneg*nonneg (Q.<⇒≤ 0<e) (Q.≤-trans p≥0 (Q.<⇒≤ p<m))
          bs<1 : (e *q m) *q s <q 1ℚ
          bs<1 = Q.<-resp-≈ (Q.≈-sym (Q.≈-trans (solveℚ #3 (λ e m s → (e ⊛ m) ⊛ s ≐ (m ⊛ s) ⊛ e) Q.≈-refl e m s)
                                                (cancel-inv′ se≈1 m)))
                            Q.≈-refl m<1
          -- p·s = p·a′ + p·δ < p·a′ + a′·(m − p) = a′·m
          pδ<δ : p *q δ <q δ
          pδ<δ = Q.<-resp-≈ Q.≈-refl (Q.*-identityˡ δ) (Q.*-monoʳ-<-pos 0<δ p<1)
            where p<1 : p <q 1ℚ
                  p<1 = Q.<-trans p<m m<1
          δ≤ : δ ≤q a′ *q (m +q -q p)
          δ≤ = Q.*-monoʳ-≤-nonneg (Q.<⇒≤ 0<m-p) w₀≤a′
          ps<a′m : p *q s <q a′ *q m
          ps<a′m = Q.<-resp-≈ (Q.≈-sym (Q.*-distribˡ-+ p a′ δ))
                     (solveℚ #3 (λ p a m → p ⊛ a ⊕ a ⊛ (m ⊕ (⊝ p)) ≐ a ⊛ m) Q.≈-refl p a′ m)
                     (Q.+-monoʳ-< (p *q a′) (Q.<-≤-trans pδ<δ δ≤))
          p<a′b : p <q a′ *q (e *q m)
          p<a′b = Q.<-resp-≈ (cancel-inv′ se≈1 p)
                    (solveℚ #3 (λ a m e → (a ⊛ m) ⊛ e ≐ a ⊛ (e ⊛ m)) Q.≈-refl a′ m e)
                    (Q.*-monoʳ-<-pos 0<e ps<a′m)
      -- s = a′ + δ is positive
      pos-s : ∀ {p m} a′ → p <q m → 0ℚ ≤q a′ → 0ℚ <q a′ +q w₀ *q (m +q -q p)
      pos-s {p} {m} a′ p<m a′≥0 = Q.≤-<-trans a′≥0 (Q.<+pos (Q.pos*pos 0<w₀ 0<m-p) a′)
        where
          0<m-p : 0ℚ <q m +q -q p
          0<m-p = Q.<-resp-≈ (Q.+-inverseʳ p) Q.≈-refl (Q.+-monoˡ-< (-q p) p<m)
      -- choosing a′ = max(a, w₀)
      choose : ∀ {p m a} → 0ℚ ≤q p → p <q m → m <q 1ℚ → L x a → ¬ L x (a +q w₀ *q (m +q -q p)) →
               a ≤q w₀ ⊎ w₀ ≤q a → L (x ⊙ inv⁺ x 0<x) p
      choose {p} {m} {a} p≥0 p<m m<1 a∈x a+δ∉x (inj₁ a≤w₀) =
        finish p≥0 p<m m<1 Q.≤-refl w₀∈x (∉-up x a+δ∉x (Q.+-monoˡ-≤ (w₀ *q (m +q -q p)) a≤w₀))
               (Q.*-inverseʳ (w₀ +q w₀ *q (m +q -q p)) {Q.pos⇒≉0 (pos-s w₀ p<m (Q.<⇒≤ 0<w₀))})
      choose {p} {m} {a} p≥0 p<m m<1 a∈x a+δ∉x (inj₂ w₀≤a) =
        finish p≥0 p<m m<1 w₀≤a a∈x a+δ∉x
               (Q.*-inverseʳ (a +q w₀ *q (m +q -q p)) {Q.pos⇒≉0 (pos-s a p<m (Q.≤-trans (Q.<⇒≤ 0<w₀) w₀≤a))})
      nonneg-case : ∀ {p} → 0ℚ ≤q p → p <q 1ℚ → L (x ⊙ inv⁺ x 0<x) p
      nonneg-case {p} p≥0 p<1 =
        choose p≥0 (proj₁ dens) (proj₂ dens) (proj₁ (proj₂ apx)) (proj₂ (proj₂ apx))
               (Q.≤-total (proj₁ apx) w₀)
        where
          dens : p <q Q.mid p 1ℚ × Q.mid p 1ℚ <q 1ℚ
          dens = Q.density p<1
          0<δ : 0ℚ <q w₀ *q (Q.mid p 1ℚ +q -q p)
          0<δ = Q.pos*pos 0<w₀ (Q.<-resp-≈ (Q.+-inverseʳ p) Q.≈-refl (Q.+-monoˡ-< (-q p) (proj₁ dens)))
          apx : Σ[ a ∈ ℚ ] (L x a × ¬ L x (a +q w₀ *q (Q.mid p 1ℚ +q -q p)))
          apx = approx x 0<δ
      by-cases : ∀ {p} → p <q 1ℚ → p <q 0ℚ ⊎ 0ℚ ≤q p → L (x ⊙ inv⁺ x 0<x) p
      by-cases p<1 (inj₁ p<0) = inj₁ p<0
      by-cases p<1 (inj₂ p≥0) = nonneg-case p≥0 p<1
      from : ∀ {p} → p <q 1ℚ → L (x ⊙ inv⁺ x 0<x) p
      from {p} p<1 = by-cases p<1 (neg-or-nonneg p)

------------------------------------------------------------------------
-- Multiplication of real numbers
--
-- The expansion of (a − b)·(c − d) for non-negative a, b, c, d:
--
--   F a b c d = (a ⊙ c + b ⊙ d) − (a ⊙ d + b ⊙ c),
--
-- and x · y = F x⁺ x⁻ y⁺ y⁻.

opaque
  F : ℝ → ℝ → ℝ → ℝ → ℝ
  F a b c d = (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)

  F-def : ∀ a b c d → F a b c d ≃ (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)
  F-def a b c d = ≃-refl

infixl 7 _*_

_*_ : ℝ → ℝ → ℝ
x * y = F (x ⁺) (x ⁻) (y ⁺) (y ⁻)

-- The expansion is symmetric.
F-swap : ∀ a b c d → F a b c d ≃ F c d a b
F-swap a b c d = ≃R.begin
  F a b c d                               ≃R.≈⟨ F-def a b c d ⟩
  (a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)     ≃R.≈⟨ +-cong (+-cong (⊙-comm a c) (⊙-comm b d)) (-‿cong swap) ⟩
  (c ⊙ a + d ⊙ b) + - (c ⊙ b + d ⊙ a)     ≃R.≈⟨ ≃-sym (F-def c d a b) ⟩
  F c d a b                               ≃R.∎
  where
    swap : a ⊙ d + b ⊙ c ≃ c ⊙ b + d ⊙ a
    swap = ≃-trans (+-comm (a ⊙ d) (b ⊙ c)) (+-cong (⊙-comm b c) (⊙-comm a d))

-- The expansion does not depend on the decomposition of the first
-- factor:  if a − b = a′ − b′ (i.e. a + b′ = a′ + b), then
-- F a b c d = F a′ b′ c d.  This is where distributivity of ⊙ over
-- sums of non-negative reals is used.
F-left : ∀ {a b a′ b′} → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ a′ → 0ℝ ≤ b′ → a + b′ ≃ a′ + b →
         ∀ c d → F a b c d ≃ F a′ b′ c d
F-left {a} {b} {a′} {b′} a≥0 b≥0 a′≥0 b′≥0 eq c d =
  ≃-trans (F-def a b c d) (≃-trans (sub-≃ key) (≃-sym (F-def a′ b′ c d)))
  where
    eq′ : b + a′ ≃ b′ + a
    eq′ = ≃-trans (+-comm b a′) (≃-trans (≃-sym eq) (+-comm a b′))
    key : (a ⊙ c + b ⊙ d) + (a′ ⊙ d + b′ ⊙ c) ≃ (a′ ⊙ c + b′ ⊙ d) + (a ⊙ d + b ⊙ c)
    key = ≃R.begin
      (a ⊙ c + b ⊙ d) + (a′ ⊙ d + b′ ⊙ c)   ≃R.≈⟨ swap-out (a ⊙ c) (b ⊙ d) (a′ ⊙ d) (b′ ⊙ c) ⟩
      (a ⊙ c + b′ ⊙ c) + (b ⊙ d + a′ ⊙ d)   ≃R.≈⟨ +-cong (≃-sym (⊙-distribʳ a≥0 b′≥0 c)) (≃-sym (⊙-distribʳ b≥0 a′≥0 d)) ⟩
      (a + b′) ⊙ c + (b + a′) ⊙ d           ≃R.≈⟨ +-cong (⊙-cong eq (≃-refl {c})) (⊙-cong eq′ (≃-refl {d})) ⟩
      (a′ + b) ⊙ c + (b′ + a) ⊙ d           ≃R.≈⟨ +-cong (⊙-distribʳ a′≥0 b≥0 c) (⊙-distribʳ b′≥0 a≥0 d) ⟩
      (a′ ⊙ c + b ⊙ c) + (b′ ⊙ d + a ⊙ d)   ≃R.≈⟨ ≃-sym (swap-out (a′ ⊙ c) (b′ ⊙ d) (a ⊙ d) (b ⊙ c)) ⟩
      (a′ ⊙ c + b′ ⊙ d) + (a ⊙ d + b ⊙ c)   ≃R.∎

-- The key lemma: the product can be computed from ANY decomposition of
-- the factors as differences of non-negative reals.
*-rep : ∀ {x y a b c d} → 0ℝ ≤ a → 0ℝ ≤ b → 0ℝ ≤ c → 0ℝ ≤ d →
        x ≃ a + - b → y ≃ c + - d → x * y ≃ F a b c d
*-rep {x} {y} {a} {b} {c} {d} a≥0 b≥0 c≥0 d≥0 x≃ y≃ = ≃R.begin
  F (x ⁺) (x ⁻) (y ⁺) (y ⁻)    ≃R.≈⟨ F-left (⁺-nonneg x) (⁻-nonneg x) a≥0 b≥0 ex (y ⁺) (y ⁻) ⟩
  F a b (y ⁺) (y ⁻)            ≃R.≈⟨ F-swap a b (y ⁺) (y ⁻) ⟩
  F (y ⁺) (y ⁻) a b            ≃R.≈⟨ F-left (⁺-nonneg y) (⁻-nonneg y) c≥0 d≥0 ey a b ⟩
  F c d a b                    ≃R.≈⟨ F-swap c d a b ⟩
  F a b c d                    ≃R.∎
  where
    ex : x ⁺ + b ≃ a + x ⁻
    ex = sub-≃⁻ (≃-trans (≃-sym (⁺-⁻ x)) x≃)
    ey : y ⁺ + d ≃ c + y ⁻
    ey = sub-≃⁻ (≃-trans (≃-sym (⁺-⁻ y)) y≃)

-- Decompositions used below.
private
  rep-nonneg : ∀ x → x ≃ x + - 0ℝ
  rep-nonneg x = ≃-sym (sub-0 x)

  F-nonneg₁ : ∀ a b c d → 0ℝ ≤ a ⊙ c + b ⊙ d
  F-nonneg₁ a b c d = nonneg-+ (⊙-nonneg a c) (⊙-nonneg b d)

  0≤0 : 0ℝ ≤ 0ℝ
  0≤0 = ≤-refl

------------------------------------------------------------------------
-- The field laws

-- Multiplication is well defined on equal reals.
*-cong : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x * y ≃ x′ * y′
*-cong {x} {x′} {y} {y′} x≃x′ y≃y′ =
  ≃-sym (*-rep (⁺-nonneg x) (⁻-nonneg x) (⁺-nonneg y) (⁻-nonneg y)
               (≃-trans (≃-sym x≃x′) (⁺-⁻ x)) (≃-trans (≃-sym y≃y′) (⁺-⁻ y)))

*-comm : ∀ x y → x * y ≃ y * x
*-comm x y = F-swap (x ⁺) (x ⁻) (y ⁺) (y ⁻)

*-zeroˡ : ∀ x → 0ℝ * x ≃ 0ℝ
*-zeroˡ x = ≃R.begin
  0ℝ * x                                                ≃R.≈⟨ *-rep 0≤0 0≤0 (⁺-nonneg x) (⁻-nonneg x) (rep-nonneg 0ℝ) (⁺-⁻ x) ⟩
  F 0ℝ 0ℝ (x ⁺) (x ⁻)                                   ≃R.≈⟨ F-def 0ℝ 0ℝ (x ⁺) (x ⁻) ⟩
  (0ℝ ⊙ x ⁺ + 0ℝ ⊙ x ⁻) + - (0ℝ ⊙ x ⁻ + 0ℝ ⊙ x ⁺)       ≃R.≈⟨ +-cong (+-cong (⊙-zeroˡ (x ⁺)) (⊙-zeroˡ (x ⁻)))
                                                                      (-‿cong (+-cong (⊙-zeroˡ (x ⁻)) (⊙-zeroˡ (x ⁺)))) ⟩
  (0ℝ + 0ℝ) + - (0ℝ + 0ℝ)                               ≃R.≈⟨ sub-self (0ℝ + 0ℝ) ⟩
  0ℝ                                                    ≃R.∎

*-zeroʳ : ∀ x → x * 0ℝ ≃ 0ℝ
*-zeroʳ x = ≃-trans (*-comm x 0ℝ) (*-zeroˡ x)

*-identityˡ : ∀ x → 1ℝ * x ≃ x
*-identityˡ x = ≃R.begin
  1ℝ * x                                                ≃R.≈⟨ *-rep 0≤1 0≤0 (⁺-nonneg x) (⁻-nonneg x) (rep-nonneg 1ℝ) (⁺-⁻ x) ⟩
  F 1ℝ 0ℝ (x ⁺) (x ⁻)                                   ≃R.≈⟨ F-def 1ℝ 0ℝ (x ⁺) (x ⁻) ⟩
  (1ℝ ⊙ x ⁺ + 0ℝ ⊙ x ⁻) + - (1ℝ ⊙ x ⁻ + 0ℝ ⊙ x ⁺)       ≃R.≈⟨ +-cong (+-cong (⊙-identityˡ (⁺-nonneg x)) (⊙-zeroˡ (x ⁻)))
                                                                      (-‿cong (+-cong (⊙-identityˡ (⁻-nonneg x)) (⊙-zeroˡ (x ⁺)))) ⟩
  (x ⁺ + 0ℝ) + - (x ⁻ + 0ℝ)                             ≃R.≈⟨ +-cong (+-identityʳ (x ⁺)) (-‿cong (+-identityʳ (x ⁻))) ⟩
  x ⁺ + - (x ⁻)                                         ≃R.≈⟨ ≃-sym (⁺-⁻ x) ⟩
  x                                                     ≃R.∎

*-identityʳ : ∀ x → x * 1ℝ ≃ x
*-identityʳ x = ≃-trans (*-comm x 1ℝ) (*-identityˡ x)

-- Distributivity: with x = a − b, y = c − d, z = e − f, both sides
-- expand to the same eight products.
*-distribˡ-+ : ∀ x y z → x * (y + z) ≃ x * y + x * z
*-distribˡ-+ x y z = ≃R.begin
  x * (y + z)
    ≃R.≈⟨ *-rep (⁺-nonneg x) (⁻-nonneg x) (nonneg-+ c≥0 e≥0) (nonneg-+ d≥0 f≥0) (⁺-⁻ x) y+z≃ ⟩
  F a b (c + e) (d + f)
    ≃R.≈⟨ F-def a b (c + e) (d + f) ⟩
  (a ⊙ (c + e) + b ⊙ (d + f)) + - (a ⊙ (d + f) + b ⊙ (c + e))
    ≃R.≈⟨ +-cong (+-cong (⊙-distribˡ a c≥0 e≥0) (⊙-distribˡ b d≥0 f≥0))
                 (-‿cong (+-cong (⊙-distribˡ a d≥0 f≥0) (⊙-distribˡ b c≥0 e≥0))) ⟩
  ((a ⊙ c + a ⊙ e) + (b ⊙ d + b ⊙ f)) + - ((a ⊙ d + a ⊙ f) + (b ⊙ c + b ⊙ e))
    ≃R.≈⟨ +-cong (swap-mid (a ⊙ c) (a ⊙ e) (b ⊙ d) (b ⊙ f)) (-‿cong (swap-mid (a ⊙ d) (a ⊙ f) (b ⊙ c) (b ⊙ e))) ⟩
  ((a ⊙ c + b ⊙ d) + (a ⊙ e + b ⊙ f)) + - ((a ⊙ d + b ⊙ c) + (a ⊙ f + b ⊙ e))
    ≃R.≈⟨ ≃-sym (sub-+ (a ⊙ c + b ⊙ d) (a ⊙ d + b ⊙ c) (a ⊙ e + b ⊙ f) (a ⊙ f + b ⊙ e)) ⟩
  ((a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c)) + ((a ⊙ e + b ⊙ f) + - (a ⊙ f + b ⊙ e))
    ≃R.≈⟨ ≃-sym (+-cong (F-def a b c d) (F-def a b e f)) ⟩
  x * y + x * z
    ≃R.∎
  where
    a b c d e f : ℝ
    a = x ⁺
    b = x ⁻
    c = y ⁺
    d = y ⁻
    e = z ⁺
    f = z ⁻
    c≥0 : 0ℝ ≤ c
    c≥0 = ⁺-nonneg y
    d≥0 : 0ℝ ≤ d
    d≥0 = ⁻-nonneg y
    e≥0 : 0ℝ ≤ e
    e≥0 = ⁺-nonneg z
    f≥0 : 0ℝ ≤ f
    f≥0 = ⁻-nonneg z
    y+z≃ : y + z ≃ (c + e) + - (d + f)
    y+z≃ = ≃-trans (+-cong (⁺-⁻ y) (⁺-⁻ z)) (sub-+ c d e f)

*-distribʳ-+ : ∀ x y z → (y + z) * x ≃ y * x + z * x
*-distribʳ-+ x y z =
  ≃-trans (*-comm (y + z) x) (≃-trans (*-distribˡ-+ x y z) (+-cong (*-comm x y) (*-comm x z)))

-- Associativity: with x = a − b, y = c − d, z = e − f, both (xy)z and
-- x(yz) expand to the same eight triple products.
*-assoc : ∀ x y z → (x * y) * z ≃ x * (y * z)
*-assoc x y z = ≃R.begin
  (x * y) * z
    ≃R.≈⟨ *-rep (F-nonneg₁ a b c d) (F-nonneg₁ a b d c) e≥0 f≥0 (F-def a b c d) (⁺-⁻ z) ⟩
  F P N e f
    ≃R.≈⟨ F-def P N e f ⟩
  (P ⊙ e + N ⊙ f) + - (P ⊙ f + N ⊙ e)
    ≃R.≈⟨ +-cong (+-cong (⊙-distribʳ (⊙-nonneg a c) (⊙-nonneg b d) e) (⊙-distribʳ (⊙-nonneg a d) (⊙-nonneg b c) f))
                 (-‿cong (+-cong (⊙-distribʳ (⊙-nonneg a c) (⊙-nonneg b d) f) (⊙-distribʳ (⊙-nonneg a d) (⊙-nonneg b c) e))) ⟩
  (((a ⊙ c) ⊙ e + (b ⊙ d) ⊙ e) + ((a ⊙ d) ⊙ f + (b ⊙ c) ⊙ f)) +
    - (((a ⊙ c) ⊙ f + (b ⊙ d) ⊙ f) + ((a ⊙ d) ⊙ e + (b ⊙ c) ⊙ e))
    ≃R.≈⟨ +-cong (+-cong (+-cong (⊙-assoc a c e) (⊙-assoc b d e)) (+-cong (⊙-assoc a d f) (⊙-assoc b c f)))
                 (-‿cong (+-cong (+-cong (⊙-assoc a c f) (⊙-assoc b d f)) (+-cong (⊙-assoc a d e) (⊙-assoc b c e)))) ⟩
  ((a ⊙ (c ⊙ e) + b ⊙ (d ⊙ e)) + (a ⊙ (d ⊙ f) + b ⊙ (c ⊙ f))) +
    - ((a ⊙ (c ⊙ f) + b ⊙ (d ⊙ f)) + (a ⊙ (d ⊙ e) + b ⊙ (c ⊙ e)))
    ≃R.≈⟨ +-cong (swap-mid′ (a ⊙ (c ⊙ e)) (b ⊙ (d ⊙ e)) (a ⊙ (d ⊙ f)) (b ⊙ (c ⊙ f)))
                 (-‿cong (swap-mid′ (a ⊙ (c ⊙ f)) (b ⊙ (d ⊙ f)) (a ⊙ (d ⊙ e)) (b ⊙ (c ⊙ e)))) ⟩
  ((a ⊙ (c ⊙ e) + a ⊙ (d ⊙ f)) + (b ⊙ (c ⊙ f) + b ⊙ (d ⊙ e))) +
    - ((a ⊙ (c ⊙ f) + a ⊙ (d ⊙ e)) + (b ⊙ (c ⊙ e) + b ⊙ (d ⊙ f)))
    ≃R.≈⟨ ≃-sym (+-cong (+-cong (⊙-distribˡ a (⊙-nonneg c e) (⊙-nonneg d f)) (⊙-distribˡ b (⊙-nonneg c f) (⊙-nonneg d e)))
                        (-‿cong (+-cong (⊙-distribˡ a (⊙-nonneg c f) (⊙-nonneg d e)) (⊙-distribˡ b (⊙-nonneg c e) (⊙-nonneg d f))))) ⟩
  (a ⊙ Q′ + b ⊙ M) + - (a ⊙ M + b ⊙ Q′)
    ≃R.≈⟨ ≃-sym (F-def a b Q′ M) ⟩
  F a b Q′ M
    ≃R.≈⟨ ≃-sym (*-rep (⁺-nonneg x) (⁻-nonneg x) (F-nonneg₁ c d e f) (F-nonneg₁ c d f e) (⁺-⁻ x) (F-def c d e f)) ⟩
  x * (y * z)
    ≃R.∎
  where
    a b c d e f : ℝ
    a = x ⁺
    b = x ⁻
    c = y ⁺
    d = y ⁻
    e = z ⁺
    f = z ⁻
    e≥0 : 0ℝ ≤ e
    e≥0 = ⁺-nonneg z
    f≥0 : 0ℝ ≤ f
    f≥0 = ⁻-nonneg z
    -- x·y = P − N  and  y·z = Q′ − M
    P N Q′ M : ℝ
    P  = a ⊙ c + b ⊙ d
    N  = a ⊙ d + b ⊙ c
    Q′ = c ⊙ e + d ⊙ f
    M  = c ⊙ f + d ⊙ e

-- Signs: (−x)·y = −(x·y) = x·(−y).
*-negˡ : ∀ x y → (- x) * y ≃ - (x * y)
*-negˡ x y = ≃R.begin
  (- x) * y
    ≃R.≈⟨ *-rep (⁻-nonneg x) (⁺-nonneg x) (⁺-nonneg y) (⁻-nonneg y) -x≃ (⁺-⁻ y) ⟩
  F b a c d
    ≃R.≈⟨ F-def b a c d ⟩
  (b ⊙ c + a ⊙ d) + - (b ⊙ d + a ⊙ c)
    ≃R.≈⟨ +-cong (+-comm (b ⊙ c) (a ⊙ d)) (-‿cong (+-comm (b ⊙ d) (a ⊙ c))) ⟩
  (a ⊙ d + b ⊙ c) + - (a ⊙ c + b ⊙ d)
    ≃R.≈⟨ ≃-sym (neg-sub (a ⊙ c + b ⊙ d) (a ⊙ d + b ⊙ c)) ⟩
  - ((a ⊙ c + b ⊙ d) + - (a ⊙ d + b ⊙ c))
    ≃R.≈⟨ -‿cong (≃-sym (F-def a b c d)) ⟩
  - (x * y)
    ≃R.∎
  where
    a b c d : ℝ
    a = x ⁺
    b = x ⁻
    c = y ⁺
    d = y ⁻
    -x≃ : - x ≃ b + - a
    -x≃ = ≃-trans (-‿cong (⁺-⁻ x)) (neg-sub a b)

*-negʳ : ∀ x y → x * (- y) ≃ - (x * y)
*-negʳ x y = ≃-trans (*-comm x (- y)) (≃-trans (*-negˡ y x) (-‿cong (*-comm y x)))

------------------------------------------------------------------------
-- On non-negative reals, x · y is Rudin's product x ⊙ y.

*-nonneg≃⊙ : ∀ {x y} → 0ℝ ≤ x → 0ℝ ≤ y → x * y ≃ x ⊙ y
*-nonneg≃⊙ {x} {y} 0≤x 0≤y = ≃R.begin
  x * y                                           ≃R.≈⟨ *-rep 0≤x 0≤0 0≤y 0≤0 (rep-nonneg x) (rep-nonneg y) ⟩
  F x 0ℝ y 0ℝ                                     ≃R.≈⟨ F-def x 0ℝ y 0ℝ ⟩
  (x ⊙ y + 0ℝ ⊙ 0ℝ) + - (x ⊙ 0ℝ + 0ℝ ⊙ y)         ≃R.≈⟨ +-cong (+-cong (≃-refl {x ⊙ y}) (⊙-zeroˡ 0ℝ))
                                                                (-‿cong (+-cong (⊙-zeroʳ x) (⊙-zeroˡ y))) ⟩
  (x ⊙ y + 0ℝ) + - (0ℝ + 0ℝ)                      ≃R.≈⟨ +-cong (+-identityʳ (x ⊙ y)) (-‿cong (+-identityˡ 0ℝ)) ⟩
  x ⊙ y + - 0ℝ                                    ≃R.≈⟨ sub-0 (x ⊙ y) ⟩
  x ⊙ y                                           ≃R.∎

-- The order: products of non-negative (positive) reals are non-negative
-- (positive).
*-nonneg : ∀ {x y} → 0ℝ ≤ x → 0ℝ ≤ y → 0ℝ ≤ x * y
*-nonneg {x} {y} 0≤x 0≤y = ≤-resp-≃ ≃-refl (≃-sym (*-nonneg≃⊙ 0≤x 0≤y)) (⊙-nonneg x y)

*-pos : ∀ {x y} → 0ℝ < x → 0ℝ < y → 0ℝ < x * y
*-pos {x} {y} 0<x 0<y = <-resp-≃ ≃-refl (≃-sym (*-nonneg≃⊙ (<⇒≤ 0<x) (<⇒≤ 0<y))) (⊙-pos 0<x 0<y)

------------------------------------------------------------------------
-- The multiplicative inverse.  For x > 0 it is Rudin's x⁻¹; for x < 0
-- it is −((−x)⁻¹).

*-inverse-pos : ∀ x (0<x : 0ℝ < x) → x * inv⁺ x 0<x ≃ 1ℝ
*-inverse-pos x 0<x = ≃-trans (*-nonneg≃⊙ (<⇒≤ 0<x) (<⇒≤ (inv⁺-pos x 0<x))) (⊙-inverse x 0<x)

*-inverse : ∀ x → ¬ (x ≃ 0ℝ) → Σ[ y ∈ ℝ ] (x * y ≃ 1ℝ)
*-inverse x x≄0 = by-cases (compare x 0ℝ)
  where
    by-cases : Tri x 0ℝ → Σ[ y ∈ ℝ ] (x * y ≃ 1ℝ)
    by-cases (tri< x<0) = - y′ , (≃R.begin
      x * (- y′)          ≃R.≈⟨ *-negʳ x y′ ⟩
      - (x * y′)          ≃R.≈⟨ ≃-sym (*-negˡ x y′) ⟩
      (- x) * y′          ≃R.≈⟨ *-inverse-pos (- x) (neg-neg x<0) ⟩
      1ℝ                  ≃R.∎)
      where
        y′ : ℝ
        y′ = inv⁺ (- x) (neg-neg x<0)
    by-cases (tri≃ x≃0) = ⊥-elim (x≄0 x≃0)
    by-cases (tri> 0<x) = inv⁺ x 0<x , *-inverse-pos x 0<x

-- 0 ≠ 1.
0≄1 : ¬ (0ℝ ≃ 1ℝ)
0≄1 e = Q.0≉1 (ι-injective e)

------------------------------------------------------------------------
-- The embedding of ℚ preserves the operations.

ι-+ : ∀ p q → ι (p +q q) ≃ ι p + ι q
ι-+ p q = ≃ʳ (≤ʳ split) (≤ʳ λ { (a , b , a<p , b<q , r<a+b) → Q.<-trans r<a+b (+-mono-< a<p b<q) })

ι-neg : ∀ p → ι (-q p) ≃ - ι p
ι-neg p = G.inverseʳ-unique (ι p) (ι (-q p)) (≃-trans (≃-sym (ι-+ p (-q p))) (ι-cong (Q.+-inverseʳ p)))

private
  -- Every rational is a difference of non-negative rationals.
  ℚ-rep : ∀ p → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (0ℚ ≤q a × 0ℚ ≤q b × p ≈q a +q -q b)
  ℚ-rep p = by-cases (Q.≤-total 0ℚ p)
    where
      by-cases : 0ℚ ≤q p ⊎ p ≤q 0ℚ → Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (0ℚ ≤q a × 0ℚ ≤q b × p ≈q a +q -q b)
      by-cases (inj₁ 0≤p) = p , 0ℚ , 0≤p , Q.≤-refl ,
                            Q.≈-sym (Q.≈-trans (Q.+-cong (Q.≈-refl {p}) Q.-0≈0) (Q.+-identityʳ p))
      by-cases (inj₂ p≤0) = 0ℚ , -q p , Q.≤-refl , Q.≤-resp-≈ Q.-0≈0 Q.≈-refl (Q.neg-anti-≤ p≤0) ,
                            solveℚ #1 (λ p → p ≐ κ 0ℤ ⊕ (⊝ (⊝ p))) Q.≈-refl p

  ι-rep : ∀ {p a b} → p ≈q a +q -q b → ι p ≃ ι a + - ι b
  ι-rep {p} {a} {b} e = ≃-trans (ι-cong e) (≃-trans (ι-+ a (-q b)) (+-cong (≃-refl {ι a}) (ι-neg b)))

  ι-*-rep : ∀ {p q a b c d} → 0ℚ ≤q a → 0ℚ ≤q b → 0ℚ ≤q c → 0ℚ ≤q d →
            p ≈q a +q -q b → q ≈q c +q -q d → ι p * ι q ≃ ι (p *q q)
  ι-*-rep {p} {q} {a} {b} {c} {d} a≥0 b≥0 c≥0 d≥0 p≈ q≈ = ≃R.begin
    ι p * ι q
      ≃R.≈⟨ *-rep (ι-mono-≤ a≥0) (ι-mono-≤ b≥0) (ι-mono-≤ c≥0) (ι-mono-≤ d≥0) (ι-rep p≈) (ι-rep q≈) ⟩
    F (ι a) (ι b) (ι c) (ι d)
      ≃R.≈⟨ F-def (ι a) (ι b) (ι c) (ι d) ⟩
    (ι a ⊙ ι c + ι b ⊙ ι d) + - (ι a ⊙ ι d + ι b ⊙ ι c)
      ≃R.≈⟨ +-cong (+-cong (ι-⊙ a≥0 c≥0) (ι-⊙ b≥0 d≥0)) (-‿cong (+-cong (ι-⊙ a≥0 d≥0) (ι-⊙ b≥0 c≥0))) ⟩
    (ι (a *q c) + ι (b *q d)) + - (ι (a *q d) + ι (b *q c))
      ≃R.≈⟨ ≃-sym (+-cong (ι-+ (a *q c) (b *q d)) (-‿cong (ι-+ (a *q d) (b *q c)))) ⟩
    ι (a *q c +q b *q d) + - ι (a *q d +q b *q c)
      ≃R.≈⟨ ≃-sym (+-cong (≃-refl {ι (a *q c +q b *q d)}) (ι-neg (a *q d +q b *q c))) ⟩
    ι (a *q c +q b *q d) + ι (-q (a *q d +q b *q c))
      ≃R.≈⟨ ≃-sym (ι-+ (a *q c +q b *q d) (-q (a *q d +q b *q c))) ⟩
    ι ((a *q c +q b *q d) +q -q (a *q d +q b *q c))
      ≃R.≈⟨ ι-cong eq ⟩
    ι (p *q q)
      ≃R.∎
    where
      eq : (a *q c +q b *q d) +q -q (a *q d +q b *q c) ≈q p *q q
      eq = Q.≈-trans (solveℚ #4 (λ a b c d → (a ⊛ c ⊕ b ⊛ d) ⊕ (⊝ (a ⊛ d ⊕ b ⊛ c)) ≐ (a ⊕ (⊝ b)) ⊛ (c ⊕ (⊝ d)))
                                Q.≈-refl a b c d)
                     (Q.*-cong (Q.≈-sym p≈) (Q.≈-sym q≈))

ι-* : ∀ p q → ι (p *q q) ≃ ι p * ι q
ι-* p q = ≃-sym (go (ℚ-rep p) (ℚ-rep q))
  where
    go : Σ[ a ∈ ℚ ] Σ[ b ∈ ℚ ] (0ℚ ≤q a × 0ℚ ≤q b × p ≈q a +q -q b) →
         Σ[ c ∈ ℚ ] Σ[ d ∈ ℚ ] (0ℚ ≤q c × 0ℚ ≤q d × q ≈q c +q -q d) → ι p * ι q ≃ ι (p *q q)
    go (a , b , a≥0 , b≥0 , p≈) (c , d , c≥0 , d≥0 , q≈) = ι-*-rep a≥0 b≥0 c≥0 d≥0 p≈ q≈

------------------------------------------------------------------------
-- ℝ is an ordered field: an instance of the record of Chapter 4.

ℝ-isOrderedField : Q.IsOrderedField _≃_ _≤_ _+_ _*_ -_ 0ℝ 1ℝ
ℝ-isOrderedField = record
  { isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }
  ; +-congᶠ = +-cong ; *-congᶠ = *-cong ; -‿congᶠ = -‿cong
  ; +-assocᶠ = +-assoc ; +-commᶠ = +-comm ; +-identityˡᶠ = +-identityˡ ; +-inverseˡᶠ = +-inverseˡ
  ; *-assocᶠ = *-assoc ; *-commᶠ = *-comm ; *-identityˡᶠ = *-identityˡ ; distribˡᶠ = *-distribˡ-+
  ; 0≉1ᶠ = 0≄1
  ; *-inverseᶠ = *-inverse
  ; ≤-resp-≈ᶠ = ≤-resp-≃ ; ≤-reflᶠ = ≤-refl ; ≤-transᶠ = ≤-trans ; ≤-antisymᶠ = ≤-antisym
  ; ≤-totalᶠ = ≤-total ; +-mono-≤ᶠ = λ z x≤y → +-monoˡ-≤ z x≤y ; *-nonnegᶠ = *-nonneg }


------------------------------------------------------------------------
-- 5.2 Completeness
--
-- A set of reals is a predicate S on ℝ.  Since ℝ itself lives in Set₁,
-- so does a statement such as "some x ∈ S contains p".  The lower part of
-- a cut, however, must be a family of *small* types ℚ → Set.  Classical
-- logic resolves this mismatch: by excluded middle every proposition is
-- either true or false, so it can be replaced by the small proposition ⊤
-- or ⊥ (a form of "propositional resizing").  Only the truth of the
-- proposition is kept, not which witness makes it true, which is all a
-- cut needs.

private
  ⟦_⟧ : ∀ {ℓ} {A : Set ℓ} → A ⊎ ¬ A → Set
  ⟦ inj₁ _ ⟧ = ⊤
  ⟦ inj₂ _ ⟧ = ⊥

  in′ : ∀ {ℓ} {A : Set ℓ} (d : A ⊎ ¬ A) → A → ⟦ d ⟧
  in′ (inj₁ _) _ = tt
  in′ (inj₂ ¬a) a = ¬a a

  out′ : ∀ {ℓ} {A : Set ℓ} (d : A ⊎ ¬ A) → ⟦ d ⟧ → A
  out′ (inj₁ a) _ = a

-- The small copy of a proposition, and the two directions of the
-- equivalence with the original.
∥_∥ : ∀ {ℓ} → Set ℓ → Set
∥ A ∥ = ⟦ excluded-middle A ⟧

∣_∣ : ∀ {ℓ} {A : Set ℓ} → A → ∥ A ∥
∣_∣ {A = A} = in′ (excluded-middle A)

unsquash : ∀ {ℓ} {A : Set ℓ} → ∥ A ∥ → A
unsquash {A = A} = out′ (excluded-middle A)

-- Sets of reals, upper bounds, and least upper bounds.  A set of reals
-- is a predicate on ℝ, with values in any universe.
SetOfReals : (ℓ : Level) → Set (lsuc 0ℓ Level.⊔ lsuc ℓ)
SetOfReals ℓ = ℝ → Set ℓ

private
  variable
    ℓ : Level

UpperBound : SetOfReals ℓ → ℝ → Set (lsuc 0ℓ Level.⊔ ℓ)
UpperBound S u = ∀ x → S x → x ≤ u

BoundedAbove : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
BoundedAbove S = ∃[ u ] UpperBound S u

NonEmpty : SetOfReals ℓ → Set (lsuc 0ℓ Level.⊔ ℓ)
NonEmpty S = ∃[ x ] S x

-- (No compatibility of S with ≃ is needed for the construction.)
--
-- The supremum of S is the union of the lower parts of its elements:
--   sup S = { p | p ∈ x for some x ∈ S }.
-- Non-emptiness of S makes it inhabited, an upper bound makes it bounded,
-- and it is closed downwards and has no largest element because every
-- lower part has these properties.
sup : (S : SetOfReals ℓ) → NonEmpty S → BoundedAbove S → ℝ
sup S (x₀ , x₀∈S) (u , u-ub) = record
  { L         = λ p → ∥ Σ[ x ∈ ℝ ] (S x × L x p) ∥
  ; L-resp    = λ p≈q h → let (x , x∈S , p∈x) = unsquash h in ∣ x , x∈S , L-resp x p≈q p∈x ∣
  ; inhabited = let (p , p∈x₀) = inhabited x₀ in p , ∣ x₀ , x₀∈S , p∈x₀ ∣
  ; bounded   = let (q , q∉u) = bounded u in
                q , λ h → let (x , x∈S , q∈x) = unsquash h in q∉u (⊆ (u-ub x x∈S) q∈x)
  ; down      = λ h p<q → let (x , x∈S , q∈x) = unsquash h in ∣ x , x∈S , down x q∈x p<q ∣
  ; rounded   = λ h → let (x , x∈S , p∈x) = unsquash h
                          (q , p<q , q∈x) = rounded x p∈x
                      in q , p<q , ∣ x , x∈S , q∈x ∣
  }

module _ (S : SetOfReals ℓ) (ne : NonEmpty S) (bd : BoundedAbove S) where

  -- sup S is an upper bound of S …
  sup-upper : UpperBound S (sup S ne bd)
  sup-upper x x∈S = ≤ʳ λ p∈x → ∣ x , x∈S , p∈x ∣

  -- … and it is the least one.
  sup-least : ∀ u → UpperBound S u → sup S ne bd ≤ u
  sup-least u u-ub = ≤ʳ λ h → let (x , x∈S , p∈x) = unsquash h in ⊆ (u-ub x x∈S) p∈x

-- Completeness (the least-upper-bound property) as a single statement.
completeness : ∀ (S : SetOfReals ℓ) → NonEmpty S → BoundedAbove S →
               Σ[ s ∈ ℝ ] (UpperBound S s × (∀ u → UpperBound S u → s ≤ u))
completeness S ne bd = sup S ne bd , sup-upper S ne bd , sup-least S ne bd

-- The supremum is unique up to equality of reals.
sup-unique : ∀ (S : SetOfReals ℓ) {s t} →
             UpperBound S s → (∀ u → UpperBound S u → s ≤ u) →
             UpperBound S t → (∀ u → UpperBound S u → t ≤ u) → s ≃ t
sup-unique S {s} {t} s-ub s-least t-ub t-least = ≃ʳ (s-least t t-ub) (t-least s s-ub)

------------------------------------------------------------------------
-- The Archimedean property of ℝ: every real is below some natural number.
-- A rational q outside x bounds x, and q is below some natural number.

archimedean : ∀ x → ∃[ n ] (x < ι (↑ (⁺ n)))
archimedean x = n , <ʳ q q∉x q<n
  where
    q : ℚ
    q = proj₁ (bounded x)
    q∉x : ¬ L x q
    q∉x = proj₂ (bounded x)
    n : ℕ
    n = proj₁ (Q.archimedean q)
    q<n : q <q ↑ (⁺ n)
    q<n = proj₂ (Q.archimedean q)

------------------------------------------------------------------------
-- √2: irrational, but a real number
--
-- First the classical number-theoretic fact, over ℕ: if m² = 2n² then
-- n = 0.  (Infinite descent: m² is even, so m = 2k; then n² = 2k², so
-- n = 2j, and k² = 2j² with j < n.)

private
  open N using () renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)

  -- Parity of a natural number: n = k + k or n = (k + k) + 1.  (As in
  -- Ch3Integers, where these helpers are private.)
  data Parity : ℕ → Set where
    even : ∀ k → Parity (k +ℕ k)
    odd  : ∀ k → Parity (suc (k +ℕ k))

  parity : ∀ n → Parity n
  parity zero = even 0
  parity (suc n) with parity n
  ... | even k = odd k
  ... | odd k  = ≡.subst Parity (≡.cong suc (N.+-suc k k)) (even (suc k))

  double-injective : ∀ {m n} → m +ℕ m ≡ n +ℕ n → m ≡ n
  double-injective {zero}  {zero}  _ = refl
  double-injective {zero}  {suc n} ()
  double-injective {suc m} {zero}  ()
  double-injective {suc m} {suc n} e =
    ≡.cong suc (double-injective (N.suc-injective
      (≡.trans (≡.sym (N.+-suc m m)) (≡.trans (N.suc-injective e) (N.+-suc n n)))))

  even≢odd : ∀ m n → m +ℕ m ≢ suc (n +ℕ n)
  even≢odd zero    n ()
  even≢odd (suc m) zero e with ≡.trans (≡.sym (N.+-suc m m)) (N.suc-injective e)
  ... | ()
  even≢odd (suc m) (suc n) e =
    even≢odd m n (N.suc-injective (≡.trans (≡.sym (N.+-suc m m))
                    (≡.trans (N.suc-injective e) (≡.cong suc (N.+-suc n n)))))

  open N.ℕ-Solver using () renaming (solve to solveℕ; _:+_ to _⊞_; _:*_ to _⊠_; _:=_ to _≑_; con to κℕ)

  sq-even : ∀ k → (k +ℕ k) *ℕ (k +ℕ k) ≡ (k *ℕ k +ℕ k *ℕ k) +ℕ (k *ℕ k +ℕ k *ℕ k)
  sq-even = solveℕ #1 (λ k → (k ⊞ k) ⊠ (k ⊞ k) ≑ (k ⊠ k ⊞ k ⊠ k) ⊞ (k ⊠ k ⊞ k ⊠ k)) refl

  -- (2k + 1)² = 2t + 1 with t = 2(k² + k)
  half-odd-sq : ℕ → ℕ
  half-odd-sq k = (k *ℕ k +ℕ k) +ℕ (k *ℕ k +ℕ k)

  sq-odd : ∀ k → suc (k +ℕ k) *ℕ suc (k +ℕ k) ≡ suc (half-odd-sq k +ℕ half-odd-sq k)
  sq-odd = solveℕ #1 (λ k → (κℕ #1 ⊞ (k ⊞ k)) ⊠ (κℕ #1 ⊞ (k ⊞ k))
                          ≑ κℕ #1 ⊞ (((k ⊠ k ⊞ k) ⊞ (k ⊠ k ⊞ k)) ⊞ ((k ⊠ k ⊞ k) ⊞ (k ⊠ k ⊞ k)))) refl

  -- j + 1 < (j + 1) + (j + 1)
  suc<double : ∀ j → suc j N.< suc j +ℕ suc j
  suc<double j = j , ≡.cong suc (≡.sym (N.+-suc j j))

-- m² = 2n² only for n = 0.
no-square-root-of-2ℕ : ∀ n m → m *ℕ m ≡ n *ℕ n +ℕ n *ℕ n → n ≡ zero
no-square-root-of-2ℕ = N.strong-induction P step
  where
    P : ℕ → Set
    P n = ∀ m → m *ℕ m ≡ n *ℕ n +ℕ n *ℕ n → n ≡ zero
    -- with m = 2k: n² = 2k²; decide the parity of n.
    halve : ∀ n → (∀ j → j N.< n → P j) → ∀ k → k *ℕ k +ℕ k *ℕ k ≡ n *ℕ n → n ≡ zero
    halve n ih k e with parity n
    ... | odd j  = ⊥-elim (even≢odd (k *ℕ k) (half-odd-sq j) (≡.trans e (sq-odd j)))
    ... | even zero    = refl
    ... | even (suc j) = ⊥-elim (N.zero≢suc (≡.sym (ih (suc j) (suc<double j) k
                            (double-injective (≡.trans e (sq-even (suc j)))))))
    step : ∀ n → (∀ j → j N.< n → P j) → P n
    step n ih m e with parity m
    ... | odd k  = ⊥-elim (even≢odd (n *ℕ n) (half-odd-sq k) (≡.trans (≡.sym e) (sq-odd k)))
    ... | even k = halve n ih k (double-injective (≡.trans (≡.sym (sq-even k)) e))

-- Now over ℚ.  The rational 2:
two : ℚ
two = ↑ (⁺ 2)

private
  open Z.ℤ-Solver using () renaming (solve to solveℤ; _:+_ to _⊕ᶻ_; _:*_ to _⊛ᶻ_; :-_ to ⊝ᶻ_; _:=_ to _≐ᶻ_; con to κᶻ)
  module ZR = Z.≈-Reasoning

  -- The one place where we look inside rational multiplication: for
  -- q = a/b, the equation q·q = 2 is the integer equation a·a·1 = 2·b·b.
  opaque
    unfolding Q._*_
    sq≈2⇒ : ∀ a b .(b>0 : Z.Pos b) → Q.frac a b b>0 *q Q.frac a b b>0 ≈q two →
            (a Z.* a) Z.* 1ℤ Z.≈ ⁺ 2 Z.* (b Z.* b)
    sq≈2⇒ a b b>0 e = Q.unwrap e

  -- Every integer square is the square of a natural number.
  int-square : ∀ a → ∃[ n ] (a Z.* a Z.≈ ⁺ (n N.* n))
  int-square a = from-sign (Z.sign a)
    where
      from-sign : Z.Sign a → ∃[ n ] (a Z.* a Z.≈ ⁺ (n N.* n))
      from-sign (Z.nonneg n a≈n) = n , Z.≈-trans (Z.*-cong a≈n a≈n) (Z.≈-sym (Z.⁺-* n n))
      from-sign (Z.negsuc n a≈-n) = suc n , (begin
        a Z.* a                                   ≈⟨ Z.*-cong a≈-n a≈-n ⟩
        Z.-[ suc n ] Z.* Z.-[ suc n ]             ≈⟨ Z.≈-sym (Z.*-cong (Z.-⁺≈-[] (suc n)) (Z.-⁺≈-[] (suc n))) ⟩
        (Z.- ⁺ suc n) Z.* (Z.- ⁺ suc n)           ≈⟨ solveℤ #1 (λ x → (⊝ᶻ x) ⊛ᶻ (⊝ᶻ x) ≐ᶻ x ⊛ᶻ x) Z.≈-refl (⁺ suc n) ⟩
        ⁺ suc n Z.* ⁺ suc n                       ≈⟨ Z.≈-sym (Z.⁺-* (suc n) (suc n)) ⟩
        ⁺ (suc n N.* suc n)                       ∎)
        where open ZR

-- √2 is irrational: no rational squares to 2.
√2-irrational : ¬ (Σ[ q ∈ ℚ ] (q *q q ≈q two))
√2-irrational (q@(Q.frac a b _) , e) = N.zero≢suc (≡.sym (no-square-root-of-2ℕ s n (Z.⁺-injective chain)))
  where
    k : ℕ
    k = proj₁ (Z.pos⇒∃ (Q.den>0 q))
    b≈ : b Z.≈ ⁺ suc k
    b≈ = proj₂ (Z.pos⇒∃ (Q.den>0 q))
    s : ℕ
    s = suc k
    n : ℕ
    n = proj₁ (int-square a)
    aa≈ : a Z.* a Z.≈ ⁺ (n N.* n)
    aa≈ = proj₂ (int-square a)
    chain : ⁺ (n N.* n) Z.≈ ⁺ (s N.* s N.+ s N.* s)
    chain = begin
      ⁺ (n N.* n)                       ≈⟨ Z.≈-sym aa≈ ⟩
      a Z.* a                           ≈⟨ Z.≈-sym (Z.*-identityʳ (a Z.* a)) ⟩
      (a Z.* a) Z.* 1ℤ                  ≈⟨ sq≈2⇒ a b (Q.den>0 q) e ⟩
      ⁺ 2 Z.* (b Z.* b)                 ≈⟨ solveℤ #1 (λ x → κᶻ (⁺ 2) ⊛ᶻ x ≐ᶻ x ⊕ᶻ x) Z.≈-refl (b Z.* b) ⟩
      b Z.* b Z.+ b Z.* b               ≈⟨ Z.+-cong (Z.*-cong b≈ b≈) (Z.*-cong b≈ b≈) ⟩
      ⁺ s Z.* ⁺ s Z.+ ⁺ s Z.* ⁺ s       ≈⟨ Z.≈-sym (Z.+-cong (Z.⁺-* s s) (Z.⁺-* s s)) ⟩
      ⁺ (s N.* s) Z.+ ⁺ (s N.* s)       ≈⟨ Z.≈-sym (Z.⁺-+ (s N.* s) (s N.* s)) ⟩
      ⁺ (s N.* s N.+ s N.* s)           ∎
      where open ZR

-- Facts about the rational 2.
private
  0<2 : 0ℚ <q two
  0<2 = Q.num>0⇒0< {two} (Z.⁺suc-pos 1)

  1+1≈2 : 1ℚ +q 1ℚ ≈q two
  1+1≈2 = solveℚ #1 (λ _ → κ 1ℤ ⊕ κ 1ℤ ≐ κ (⁺ 2)) Q.≈-refl 0ℚ

  1<2 : 1ℚ <q two
  1<2 = Q.<-resp-≈ Q.≈-refl 1+1≈2 (Q.<+pos Q.0<1 1ℚ)

  2<2·2 : two <q two *q two
  2<2·2 = Q.<-resp-≈ (Q.*-identityʳ two) Q.≈-refl (Q.*-monoˡ-<-pos 0<2 1<2)

  -- Squaring is increasing on the non-negative rationals.
  sq-mono : ∀ {p q} → 0ℚ ≤q p → p <q q → p *q p <q q *q q
  sq-mono {p} {q} 0≤p p<q =
    Q.≤-<-trans (Q.*-monoʳ-≤-nonneg 0≤p (Q.<⇒≤ p<q)) (Q.*-monoˡ-<-pos (Q.≤-<-trans 0≤p p<q) p<q)

  -- If u·e ≈ 1 (e is 1/u) then (d·e)·u ≈ d.
  div-cancel : ∀ {u e} d → u *q e ≈q 1ℚ → (d *q e) *q u ≈q d
  div-cancel {u} {e} d ue≈1 =
    Q.≈-trans (solveℚ #3 (λ d e u → (d ⊛ e) ⊛ u ≐ d ⊛ (u ⊛ e)) Q.≈-refl d e u)
              (Q.≈-trans (Q.*-cong (Q.≈-refl {d}) ue≈1) (Q.*-identityʳ d))

  -- The upward step.  If 0 ≤ p and p² < 2, put d = 2 − p², c = 2p + 2 and
  -- h = d/c.  Then 0 < h ≤ 1 (as d ≤ 2 ≤ c), so 2p + h < c and
  --   (p + h)² = p² + h(2p + h) < p² + h·c = p² + d = 2.
  -- The inverse e = 1/c is passed as an argument with c·e = 1.
  up-c : ℚ → ℚ
  up-c p = (p +q p) +q two

  step-up′ : ∀ {p e} → 0ℚ ≤q p → p *q p <q two → up-c p *q e ≈q 1ℚ →
             ∃[ q ] (p <q q × q *q q <q two)
  step-up′ {p} {e} 0≤p pp<2 ce≈1 = p +q h , Q.<+pos 0<h p , lt
    where
      c d h : ℚ
      c = up-c p
      d = two -q p *q p
      h = d *q e
      0≤pp : 0ℚ ≤q p *q p
      0≤pp = Q.nonneg*nonneg 0≤p 0≤p
      2≤c : two ≤q c
      2≤c = Q.≤-resp-≈ (Q.+-identityˡ two) Q.≈-refl
              (Q.+-monoˡ-≤ two (Q.≤-resp-≈ (Q.+-identityʳ 0ℚ) Q.≈-refl (Q.+-mono-≤ 0≤p 0≤p)))
      0<c : 0ℚ <q c
      0<c = Q.<-≤-trans 0<2 2≤c
      0<d : 0ℚ <q d
      0<d = Q.<⇒0<- pp<2
      0<h : 0ℚ <q h
      0<h = Q.pos*pos 0<d (Q.pos-inverse 0<c ce≈1)
      hc≈d : h *q c ≈q d
      hc≈d = div-cancel d ce≈1
      d≤2 : d ≤q two
      d≤2 = Q.≤-resp-≈ (Q.≈-sym (Q.-‿def two (p *q p))) (Q.+-identityʳ two)
              (Q.+-monoʳ-≤ two (Q.≤-resp-≈ Q.≈-refl Q.-0≈0 (Q.neg-anti-≤ 0≤pp)))
      h≤1 : h ≤q 1ℚ
      h≤1 = Q.≮⇒≥ λ 1<h → Q.<-irrefl (Q.<-≤-trans
              (Q.<-resp-≈ (Q.*-identityˡ c) hc≈d (Q.*-monoʳ-<-pos 0<c 1<h)) (Q.≤-trans d≤2 2≤c))
      lt₁ : h *q ((p +q p) +q h) <q h *q c
      lt₁ = Q.*-monoˡ-<-pos 0<h (Q.+-monoʳ-< (p +q p) (Q.≤-<-trans h≤1 1<2))
      expand : (p +q h) *q (p +q h) ≈q p *q p +q h *q ((p +q p) +q h)
      expand = solveℚ #2 (λ p h → (p ⊕ h) ⊛ (p ⊕ h) ≐ p ⊛ p ⊕ h ⊛ ((p ⊕ p) ⊕ h)) Q.≈-refl p h
      back : p *q p +q h *q c ≈q two
      back = Q.≈-trans (Q.+-cong (Q.≈-refl {p *q p}) (Q.≈-trans hc≈d (Q.-‿def two (p *q p))))
               (solveℚ #2 (λ s t → s ⊕ (t ⊕ (⊝ s)) ≐ t) Q.≈-refl (p *q p) two)
      lt : (p +q h) *q (p +q h) <q two
      lt = Q.<-resp-≈ (Q.≈-sym expand) back (Q.+-monoʳ-< (p *q p) lt₁)

  step-up : ∀ {p} → 0ℚ ≤q p → p *q p <q two → ∃[ q ] (p <q q × q *q q <q two)
  step-up {p} 0≤p pp<2 = step-up′ 0≤p pp<2 (Q.*-inverseʳ (up-c p) {Q.pos⇒≉0 0<c})
    where
      0<c : 0ℚ <q up-c p
      0<c = Q.<-≤-trans 0<2 (Q.≤-resp-≈ (Q.+-identityˡ two) Q.≈-refl
              (Q.+-monoˡ-≤ two (Q.≤-resp-≈ (Q.+-identityʳ 0ℚ) Q.≈-refl (Q.+-mono-≤ 0≤p 0≤p))))

  -- The downward step.  If 0 < q and 2 < q², put d = q² − 2 and
  -- h = d/(2q).  Then h < q (as d < q² < 2q·q) and
  --   (q − h)² = q² − 2qh + h² = 2 + h² > 2,
  -- so p = q − h is a positive rational below q with 2 < p².
  step-down′ : ∀ {q e} → 0ℚ <q q → two <q q *q q → (q +q q) *q e ≈q 1ℚ →
               ∃[ p ] (p <q q × 0ℚ <q p × two <q p *q p)
  step-down′ {q} {e} 0<q 2<qq ue≈1 = q -q h , Q.-pos< 0<h q , Q.<⇒0<- h<q , lt
    where
      u d h : ℚ
      u = q +q q
      d = q *q q -q two
      h = d *q e
      0<qq : 0ℚ <q q *q q
      0<qq = Q.pos*pos 0<q 0<q
      0<u : 0ℚ <q u
      0<u = Q.<-trans 0<q (Q.<+pos 0<q q)
      0<h : 0ℚ <q h
      0<h = Q.pos*pos (Q.<⇒0<- 2<qq) (Q.pos-inverse 0<u ue≈1)
      hu≈d : h *q u ≈q d
      hu≈d = div-cancel d ue≈1
      d<qq : d <q q *q q
      d<qq = Q.-pos< 0<2 (q *q q)
      qq<qu : q *q q <q q *q u
      qq<qu = Q.<-resp-≈ Q.≈-refl (Q.≈-sym (Q.*-distribˡ-+ q q q)) (Q.<+pos 0<qq (q *q q))
      h<q : h <q q
      h<q = Q.*-cancelʳ-<-pos 0<u (Q.<-resp-≈ (Q.≈-sym hu≈d) Q.≈-refl (Q.<-trans d<qq qq<qu))
      expand : (q -q h) *q (q -q h) ≈q two +q h *q h
      expand = begin
        (q -q h) *q (q -q h)                         ≈⟨ Q.*-cong (Q.-‿def q h) (Q.-‿def q h) ⟩
        (q +q -q h) *q (q +q -q h)                   ≈⟨ solveℚ #2 (λ q h → (q ⊕ (⊝ h)) ⊛ (q ⊕ (⊝ h))
                                                          ≐ (q ⊛ q ⊕ (⊝ (h ⊛ (q ⊕ q)))) ⊕ h ⊛ h) Q.≈-refl q h ⟩
        (q *q q +q -q (h *q u)) +q h *q h            ≈⟨ Q.+-cong (Q.+-cong (Q.≈-refl {q *q q})
                                                          (Q.-‿cong (Q.≈-trans hu≈d (Q.-‿def (q *q q) two))))
                                                          (Q.≈-refl {h *q h}) ⟩
        (q *q q +q -q (q *q q +q -q two)) +q h *q h  ≈⟨ solveℚ #3 (λ s t k → (s ⊕ (⊝ (s ⊕ (⊝ t)))) ⊕ k ≐ t ⊕ k)
                                                          Q.≈-refl (q *q q) two (h *q h) ⟩
        two +q h *q h                                ∎
        where open Q.≈-Reasoning
      lt : two <q (q -q h) *q (q -q h)
      lt = Q.<-resp-≈ Q.≈-refl (Q.≈-sym expand) (Q.<+pos (Q.pos*pos 0<h 0<h) two)

  step-down : ∀ {q} → 0ℚ <q q → two <q q *q q → ∃[ p ] (p <q q × 0ℚ <q p × two <q p *q p)
  step-down {q} 0<q 2<qq = step-down′ 0<q 2<qq (Q.*-inverseʳ (q +q q) {Q.pos⇒≉0 0<u})
    where
      0<u : 0ℚ <q q +q q
      0<u = Q.<-trans 0<q (Q.<+pos 0<q q)

-- The cut √2 = { p | p < 0 or p² < 2 }.
private
  √2-L : ℚ → Set
  √2-L p = p <q 0ℚ ⊎ p *q p <q two

  √2-resp : ∀ {p q} → p ≈q q → √2-L p → √2-L q
  √2-resp p≈q (inj₁ p<0)  = inj₁ (Q.<-resp-≈ p≈q Q.≈-refl p<0)
  √2-resp p≈q (inj₂ pp<2) = inj₂ (Q.<-resp-≈ (Q.*-cong p≈q p≈q) Q.≈-refl pp<2)

  2∉√2 : ¬ √2-L two
  2∉√2 (inj₁ 2<0) = Q.<-irrefl (Q.<-trans 0<2 2<0)
  2∉√2 (inj₂ 4<2) = Q.<-irrefl (Q.<-trans 4<2 2<2·2)

  -- 0 ≤ p unless p < 0.
  -- (The comparison is passed to a helper rather than analysed with
  -- `with`, which would abstract a partly evaluated `compare p 0`.)
  sign? : ∀ p → p <q 0ℚ ⊎ 0ℚ ≤q p
  sign? p = from-tri (Q.compare p 0ℚ)
    where
      from-tri : Q.Tri p 0ℚ → p <q 0ℚ ⊎ 0ℚ ≤q p
      from-tri (Q.tri< p<0) = inj₁ p<0
      from-tri (Q.tri≈ p≈0) = inj₂ (Q.≤-reflexive (Q.≈-sym p≈0))
      from-tri (Q.tri> 0<p) = inj₂ (Q.<⇒≤ 0<p)

  √2-down : ∀ {p q} → √2-L q → p <q q → √2-L p
  √2-down {p} (inj₁ q<0)  p<q = inj₁ (Q.<-trans p<q q<0)
  √2-down {p} (inj₂ qq<2) p<q = by-sign (sign? p)
    where
      by-sign : p <q 0ℚ ⊎ 0ℚ ≤q p → √2-L p
      by-sign (inj₁ p<0) = inj₁ p<0
      by-sign (inj₂ 0≤p) = inj₂ (Q.<-trans (sq-mono 0≤p p<q) qq<2)

  -- Rounded: below 0, take a midpoint; otherwise, the upward step.
  neg-rounded : ∀ {p} → p <q 0ℚ → ∃[ q ] (p <q q × √2-L q)
  neg-rounded {p} p<0 = Q.mid p 0ℚ , proj₁ (Q.density p<0) , inj₁ (proj₂ (Q.density p<0))

  √2-rounded : ∀ {p} → √2-L p → ∃[ q ] (p <q q × √2-L q)
  √2-rounded (inj₁ p<0) = neg-rounded p<0
  √2-rounded {p} (inj₂ pp<2) = by-sign (sign? p)
    where
      by-sign : p <q 0ℚ ⊎ 0ℚ ≤q p → ∃[ q ] (p <q q × √2-L q)
      by-sign (inj₁ p<0) = neg-rounded p<0
      by-sign (inj₂ 0≤p) = let (q , p<q , qq<2) = step-up 0≤p pp<2 in q , p<q , inj₂ qq<2

√2 : ℝ
√2 = record
  { L         = √2-L
  ; L-resp    = √2-resp
  ; inhabited = 0ℚ -q 1ℚ , inj₁ (Q.below 0ℚ)
  ; bounded   = two , 2∉√2
  ; down      = √2-down
  ; rounded   = √2-rounded
  }

-- √2 is not (the image of) a rational number.  If √2 = ι q then q is not
-- in √2, while every p < q is.  Compare q² with 2: q² < 2 puts q in √2;
-- q² = 2 is impossible by irrationality; and if q² > 2 the downward
-- step gives some 0 < p < q with p² > 2, so p is not in √2.
√2-not-rational : ∀ q → ¬ (√2 ≃ ι q)
√2-not-rational q √2≃q = by-cases (Q.compare (q *q q) two)
  where
    q∉ : ¬ √2-L q
    q∉ h = Q.<-irrefl (⊆ (≤₁ √2≃q) h)
    below∈ : ∀ {p} → p <q q → √2-L p
    below∈ = ⊆ (≤₂ √2≃q)
    0<q : two <q q *q q → 0ℚ <q q
    0<q 2<qq = from-sign (sign? q)
      where
        qq≈0 : q ≈q 0ℚ → q *q q ≈q 0ℚ
        qq≈0 q≈0 = Q.≈-trans (Q.*-cong q≈0 (Q.≈-refl {q})) (Q.*-zeroˡ q)
        from-sign : q <q 0ℚ ⊎ 0ℚ ≤q q → 0ℚ <q q
        from-sign (inj₁ q<0) = ⊥-elim (q∉ (inj₁ q<0))
        from-sign (inj₂ 0≤q) = Q.≰⇒> λ q≤0 → Q.<-irrefl (Q.<-trans 0<2 (Q.<-resp-≈ Q.≈-refl (qq≈0 (Q.≤-antisym q≤0 0≤q)) 2<qq))
    from-below : ∃[ p ] (p <q q × 0ℚ <q p × two <q p *q p) → ⊥
    from-below (p , p<q , 0<p , 2<pp) = contra (below∈ p<q)
      where
        contra : √2-L p → ⊥
        contra (inj₁ p<0)  = Q.<-irrefl (Q.<-trans 0<p p<0)
        contra (inj₂ pp<2) = Q.<-irrefl (Q.<-trans 2<pp pp<2)
    by-cases : Q.Tri (q *q q) two → ⊥
    by-cases (Q.tri< qq<2) = q∉ (inj₂ qq<2)
    by-cases (Q.tri≈ qq≈2) = √2-irrational (q , qq≈2)
    by-cases (Q.tri> 2<qq) = from-below (step-down (0<q 2<qq) 2<qq)

------------------------------------------------------------------------
-- 5.3 Decimal representation

-- Powers of ten.
private
  nat : ℕ → ℚ
  nat j = ↑ (⁺ j)

  ten : ℚ
  ten = nat 10

  0<10 : 0ℚ <q ten
  0<10 = Q.num>0⇒0< {ten} (Z.⁺suc-pos 9)

  tenth : ℚ
  tenth = Q._⁻¹ ten {Q.pos⇒≉0 0<10}

  10·tenth≈1 : ten *q tenth ≈q 1ℚ
  10·tenth≈1 = Q.*-inverseʳ ten {Q.pos⇒≉0 0<10}

  0<tenth : 0ℚ <q tenth
  0<tenth = Q.⁻¹-pos 0<10

  0≤nat : ∀ j → 0ℚ ≤q nat j
  0≤nat j = Q.num≥0⇒0≤ {nat j} (Z.⁺-nonneg j)

  nat-suc : ∀ m → nat (suc m) ≈q nat m +q 1ℚ
  nat-suc m = Q.≈-trans (Q.↑-cong (Z.≈-sym (Z.⁺-suc m)))
                (Q.≈-trans (Q.≈-trans (Q.↑-cong (Z.≈-sym (Z.+ᶜ≈+ 1ℤ (⁺ m)))) (Q.↑-+ 1ℤ (⁺ m)))
                           (Q.+-comm 1ℚ (nat m)))

  nat-mono-≤ : ∀ {m n} → m N.≤ n → nat m ≤q nat n
  nat-mono-≤ {m} {n} m≤n =
    Q.≤ᵠ (Z.≤-resp-≈ (Z.≈-sym (Z.*-identityʳ (⁺ m))) (Z.≈-sym (Z.*-identityʳ (⁺ n))) (Z.⁺-mono-≤ m≤n))

-- 10⁻ⁿ, and 10ⁿ as a rational.
10⁻ : ℕ → ℚ
10⁻ zero    = 1ℚ
10⁻ (suc n) = 10⁻ n *q tenth

private
  10⁺ : ℕ → ℚ
  10⁺ zero    = 1ℚ
  10⁺ (suc n) = ten *q 10⁺ n

  0<10⁻ : ∀ n → 0ℚ <q 10⁻ n
  0<10⁻ zero    = Q.0<1
  0<10⁻ (suc n) = Q.pos*pos (0<10⁻ n) 0<tenth

  -- 10 · 10⁻⁽ⁿ⁺¹⁾ = 10⁻ⁿ
  ten-10⁻ : ∀ n → nat 10 *q 10⁻ (suc n) ≈q 10⁻ n
  ten-10⁻ n = Q.≈-trans (solveℚ #3 (λ t a e → t ⊛ (a ⊛ e) ≐ a ⊛ (t ⊛ e)) Q.≈-refl ten (10⁻ n) tenth)
                (Q.≈-trans (Q.*-cong (Q.≈-refl {10⁻ n}) 10·tenth≈1) (Q.*-identityʳ (10⁻ n)))

  -- 10⁻ⁿ · 10ⁿ = 1
  10⁻·10⁺ : ∀ n → 10⁻ n *q 10⁺ n ≈q 1ℚ
  10⁻·10⁺ zero    = Q.*-identityʳ 1ℚ
  10⁻·10⁺ (suc n) =
    Q.≈-trans (solveℚ #4 (λ a e t w → (a ⊛ e) ⊛ (t ⊛ w) ≐ (a ⊛ w) ⊛ (t ⊛ e)) Q.≈-refl (10⁻ n) tenth ten (10⁺ n))
      (Q.≈-trans (Q.*-cong (10⁻·10⁺ n) 10·tenth≈1) (Q.*-identityʳ 1ℚ))

  -- n + 1 ≤ 10ⁿ
  ten≈ : ∀ w → ten *q w ≈q (w +q w) +q nat 8 *q w
  ten≈ = solveℚ #1 (λ w → κ (⁺ 10) ⊛ w ≐ (w ⊕ w) ⊕ κ (⁺ 8) ⊛ w) Q.≈-refl

  ≤+nonneg : ∀ {a b} → 0ℚ ≤q b → a ≤q a +q b
  ≤+nonneg {a} {b} 0≤b = Q.≤-resp-≈ (Q.+-identityʳ a) Q.≈-refl (Q.+-monoʳ-≤ a 0≤b)

  1≤1+ : ∀ j → 1ℚ ≤q nat j +q 1ℚ
  1≤1+ j = Q.≤-resp-≈ (Q.+-identityˡ 1ℚ) Q.≈-refl (Q.+-monoˡ-≤ 1ℚ (0≤nat j))

  n+1≤10ⁿ : ∀ n → nat n +q 1ℚ ≤q 10⁺ n
  n+1≤10ⁿ zero    = Q.≤-reflexive (Q.+-identityˡ 1ℚ)
  n+1≤10ⁿ (suc n) = Q.≤-trans (Q.≤-reflexive (Q.+-cong (nat-suc n) (Q.≈-refl {1ℚ})))
                     (Q.≤-trans (Q.+-mono-≤ (n+1≤10ⁿ n) 1≤w)
                     (Q.≤-trans (≤+nonneg (Q.nonneg*nonneg (0≤nat 8) 0≤w))
                       (Q.≤-reflexive (Q.≈-sym (ten≈ w)))))
    where
      w : ℚ
      w = 10⁺ n
      1≤w : 1ℚ ≤q w
      1≤w = Q.≤-trans (1≤1+ n) (n+1≤10ⁿ n)
      0≤w : 0ℚ ≤q w
      0≤w = Q.≤-trans (Q.<⇒≤ Q.0<1) 1≤w

-- 10⁻ⁿ becomes as small as we like.
10⁻-small : ∀ {ε} → 0ℚ <q ε → ∃[ n ] (10⁻ n <q ε)
10⁻-small {ε} 0<ε = n , Q.*-cancelʳ-<-pos 0<w (Q.<-resp-≈ (Q.≈-sym (10⁻·10⁺ n)) (Q.*-comm w ε) 1<wε)
  where
    n : ℕ
    n = proj₁ (Q.archimedean-ε 0<ε 1ℚ)
    1<nε : 1ℚ <q nat n *q ε
    1<nε = proj₂ (Q.archimedean-ε 0<ε 1ℚ)
    w : ℚ
    w = 10⁺ n
    n<w : nat n <q w
    n<w = Q.<-≤-trans (Q.<+pos Q.0<1 (nat n)) (n+1≤10ⁿ n)
    0<w : 0ℚ <q w
    0<w = Q.≤-<-trans (0≤nat n) n<w
    1<wε : 1ℚ <q w *q ε
    1<wε = Q.<-trans 1<nε (Q.*-monoʳ-<-pos 0<ε n<w)

-- Comparisons between a rational and a real, phrased through membership
-- (so that the type checker never has to compare two cuts ι p and ι q).
--   t ≤ᵣ x  means  ι t ≤ x,   x <ᵣ s  means  x < ι s.
record _≤ᵣ_ (t : ℚ) (x : ℝ) : Set where
  constructor ≤ᵣ-intro
  field ≤ᵣ-elim : ∀ p → p <q t → L x p
open _≤ᵣ_

record _<ᵣ_ (x : ℝ) (s : ℚ) : Set where
  constructor <ᵣ-intro
  field
    gap   : ℚ
    gap∉x : ¬ L x gap
    gap<s : gap <q s
open _<ᵣ_

≤ᵣ⇒≤ : ∀ {t x} → t ≤ᵣ x → ι t ≤ x
≤ᵣ⇒≤ (≤ᵣ-intro h) = ≤ʳ λ {p} → h p

≤⇒≤ᵣ : ∀ {t x} → ι t ≤ x → t ≤ᵣ x
≤⇒≤ᵣ (≤ʳ f) = ≤ᵣ-intro λ p p<t → f p<t

<ᵣ⇒< : ∀ {x s} → x <ᵣ s → x < ι s
<ᵣ⇒< (<ᵣ-intro w w∉x w<s) = <ʳ w w∉x w<s

<⇒<ᵣ : ∀ {x s} → x < ι s → x <ᵣ s
<⇒<ᵣ (<ʳ w w∉x w<s) = <ᵣ-intro w w∉x w<s

private
  ≤ᵣ-resp : ∀ {t t′ x} → t ≈q t′ → t ≤ᵣ x → t′ ≤ᵣ x
  ≤ᵣ-resp t≈t′ (≤ᵣ-intro h) = ≤ᵣ-intro λ p p<t′ → h p (Q.<-resp-≈ Q.≈-refl (Q.≈-sym t≈t′) p<t′)

  <ᵣ-resp : ∀ {x s s′} → s ≈q s′ → x <ᵣ s → x <ᵣ s′
  <ᵣ-resp s≈s′ (<ᵣ-intro w w∉x w<s) = <ᵣ-intro w w∉x (Q.<-resp-≈ Q.≈-refl s≈s′ w<s)

  <ᵣ⇒≰ᵣ : ∀ {x s} → x <ᵣ s → ¬ (s ≤ᵣ x)
  <ᵣ⇒≰ᵣ (<ᵣ-intro w w∉x w<s) (≤ᵣ-intro h) = w∉x (h w w<s)

  ≰ᵣ⇒<ᵣ : ∀ {x s} → ¬ (s ≤ᵣ x) → x <ᵣ s
  ≰ᵣ⇒<ᵣ {x} {s} ¬s≤x = pick (¬∀⇒∃¬ {P = λ p → p <q s → L x p} (λ h → ¬s≤x (≤ᵣ-intro h)))
    where
      pick : ∃[ p ] (¬ (p <q s → L x p)) → x <ᵣ s
      pick (p , ¬imp) = <ᵣ-intro p (λ p∈x → ¬imp (λ _ → p∈x)) (¬¬-elim (λ ¬p<s → ¬imp (λ p<s → ⊥-elim (¬p<s p<s))))

-- The greedy choice of a digit: the largest j ≤ k with P j, for a
-- decidable P (searching downwards from k).
private
  if-dec : ∀ {A : Set} → Dec A → ℕ → ℕ → ℕ
  if-dec (yes _) a b = a
  if-dec (no _)  a b = b

greedy : (P : ℕ → Set) → (∀ j → Dec (P j)) → ℕ → ℕ
greedy P dec zero    = zero
greedy P dec (suc k) = if-dec (dec (suc k)) (suc k) (greedy P dec k)

-- If P 0 holds and P (k + 1) fails, the greedy choice g ≤ k satisfies
-- P g and not P (g + 1).
greedy-spec : ∀ (P : ℕ → Set) (dec : ∀ j → Dec (P j)) k → P 0 → ¬ P (suc k) → P (greedy P dec k) × ¬ P (suc (greedy P dec k))
greedy-spec P dec zero    P0 ¬P1 = P0 , ¬P1
greedy-spec P dec (suc k) P0 ¬Pk+2 with dec (suc k)
... | yes Pk+1 = Pk+1 , ¬Pk+2
... | no ¬Pk+1 = greedy-spec P dec k P0 ¬Pk+1

greedy-≤ : ∀ (P : ℕ → Set) (dec : ∀ j → Dec (P j)) k → greedy P dec k N.≤ k
greedy-≤ P dec zero    = N.z≤n
greedy-≤ P dec (suc k) with dec (suc k)
... | yes _ = N.≤-refl
... | no _  = N.≤-trans (greedy-≤ P dec k) (N.n≤1+n k)

private
  +-cancelʳ-< : ∀ {a b} c → a +q c <q b +q c → a <q b
  +-cancelʳ-< {a} {b} c lt = Q.<-resp-≈ (e a) (e b) (Q.+-monoˡ-< (-q c) lt)
    where
      e : ∀ z → (z +q c) +q -q c ≈q z
      e z = solveℚ #2 (λ z c → (z ⊕ c) ⊕ (⊝ c) ≐ z) Q.≈-refl z c

  -- t + 0·u = t,   t + (m + 1)·u = (t + m·u) + u,   t + 10·10⁻⁽ⁿ⁺¹⁾ = t + 10⁻ⁿ
  +0· : ∀ t u → t +q nat 0 *q u ≈q t
  +0· = solveℚ #2 (λ t u → t ⊕ κ 0ℤ ⊛ u ≐ t) Q.≈-refl

  +suc· : ∀ t m u → t +q nat (suc m) *q u ≈q (t +q nat m *q u) +q u
  +suc· t m u = Q.≈-trans (Q.+-cong (Q.≈-refl {t}) (Q.*-cong (nat-suc m) (Q.≈-refl {u})))
                  (solveℚ #3 (λ t m u → t ⊕ (m ⊕ κ 1ℤ) ⊛ u ≐ (t ⊕ m ⊛ u) ⊕ u) Q.≈-refl t (nat m) u)

  +10· : ∀ t n → t +q nat 10 *q 10⁻ (suc n) ≈q t +q 10⁻ n
  +10· t n = Q.+-cong (Q.≈-refl {t}) (ten-10⁻ n)

-- The decimal expansion of a real x with 0 ≤ x < 1:
--   x = 0.d₁d₂d₃…,
-- digits chosen greedily.  If tₙ = 0.d₁…dₙ is the truncation with n
-- digits, then tₙ ≤ x < tₙ + 10⁻ⁿ; the next digit is the largest
-- j ∈ {0, …, 9} with tₙ + j·10⁻⁽ⁿ⁺¹⁾ ≤ x.  (Whether this inequality holds
-- is decided by excluded middle.)  Then
--   tₙ₊₁ = tₙ + dₙ₊₁·10⁻⁽ⁿ⁺¹⁾ ≤ x < tₙ₊₁ + 10⁻⁽ⁿ⁺¹⁾.
-- In the code, digit n is the (n + 1)-th digit after the decimal point.
module Decimal (x : ℝ) (0≤x : 0ℝ ≤ x) (x<1 : x < 1ℝ) where

  -- "digit j fits at position n + 1 after the truncation t"
  Fits : ℚ → ℕ → ℕ → Set
  Fits t n j = (t +q nat j *q 10⁻ (suc n)) ≤ᵣ x

  fits? : ∀ t n j → Dec (Fits t n j)
  fits? t n j = decide (Fits t n j)

  digit-of : ℚ → ℕ → ℕ
  digit-of t n = greedy (Fits t n) (fits? t n) 9

  -- The truncations tₙ and the digits.
  trunc : ℕ → ℚ
  trunc zero    = 0ℚ
  trunc (suc n) = trunc n +q nat (digit-of (trunc n) n) *q 10⁻ (suc n)

  digit : ℕ → ℕ
  digit n = digit-of (trunc n) n

  trunc-suc : ∀ n → trunc (suc n) ≡ trunc n +q nat (digit n) *q 10⁻ (suc n)
  trunc-suc n = refl

  -- Each digit is one of 0, 1, …, 9.
  digit<10 : ∀ n → digit n N.< 10
  digit<10 n = proj₁ le , ≡.cong suc (proj₂ le)
    where
      le : digit n N.≤ 9
      le = greedy-≤ (Fits (trunc n) n) (fits? (trunc n) n) 9

  -- The invariant tₙ ≤ x < tₙ + 10⁻ⁿ.
  Inv : ℕ → Set
  Inv n = trunc n ≤ᵣ x × x <ᵣ (trunc n +q 10⁻ n)

  private
    inv-step : ∀ n → Inv n → Inv (suc n)
    inv-step n (lo , hi) = proj₁ spec , <ᵣ-resp (+suc· t g u′) (≰ᵣ⇒<ᵣ (proj₂ spec))
      where
        t u′ : ℚ
        t  = trunc n
        u′ = 10⁻ (suc n)
        g : ℕ
        g = digit n
        P0 : Fits t n 0
        P0 = ≤ᵣ-resp (Q.≈-sym (+0· t u′)) lo
        ¬P10 : ¬ Fits t n 10
        ¬P10 = <ᵣ⇒≰ᵣ (<ᵣ-resp (Q.≈-sym (+10· t n)) hi)
        spec : Fits t n g × ¬ Fits t n (suc g)
        spec = greedy-spec (Fits t n) (fits? t n) 9 P0 ¬P10

  inv : ∀ n → Inv n
  inv zero    = ≤⇒≤ᵣ {0ℚ} {x} 0≤x , <ᵣ-resp (Q.≈-sym (Q.+-identityˡ 1ℚ)) (<⇒<ᵣ {x} {1ℚ} x<1)
  inv (suc n) = inv-step n (inv n)

  -- The truncations approximate x from below, with error less than 10⁻ⁿ.
  trunc-≤ : ∀ n → ι (trunc n) ≤ x
  trunc-≤ n = ≤ᵣ⇒≤ (proj₁ (inv n))

  <-trunc+ : ∀ n → x < ι (trunc n +q 10⁻ n)
  <-trunc+ n = <ᵣ⇒< (proj₂ (inv n))

  -- Every rational below x is below some truncation.
  below-trunc : ∀ {p} → L x p → ∃[ n ] (p <q trunc n)
  below-trunc {p} p∈x = n , +-cancelʳ-< ε (Q.<-resp-≈ (Q.≈-sym p+ε≈q) Q.≈-refl q<t+ε)
    where
      q : ℚ
      q = proj₁ (rounded x p∈x)
      p<q : p <q q
      p<q = proj₁ (proj₂ (rounded x p∈x))
      q∈x : L x q
      q∈x = proj₂ (proj₂ (rounded x p∈x))
      ε : ℚ
      ε = q -q p
      p+ε≈q : p +q ε ≈q q
      p+ε≈q = Q.≈-trans (Q.+-cong (Q.≈-refl {p}) (Q.-‿def q p))
                (solveℚ #2 (λ p q → p ⊕ (q ⊕ (⊝ p)) ≐ q) Q.≈-refl p q)
      n : ℕ
      n = proj₁ (10⁻-small (Q.<⇒0<- p<q))
      u<ε : 10⁻ n <q ε
      u<ε = proj₂ (10⁻-small (Q.<⇒0<- p<q))
      w : ℚ
      w = gap (proj₂ (inv n))
      w∉x : ¬ L x w
      w∉x = gap∉x (proj₂ (inv n))
      w<t+u : w <q trunc n +q 10⁻ n
      w<t+u = gap<s (proj₂ (inv n))
      q<t+ε : q <q trunc n +q ε
      q<t+ε = Q.<-trans (below x q∈x w∉x) (Q.<-trans w<t+u (Q.+-monoʳ-< (trunc n) u<ε))

  -- x is the supremum of its truncations.
  Truncations : SetOfReals 0ℓ
  Truncations y = ∃[ n ] (y ≃ ι (trunc n))

  truncations-nonempty : NonEmpty Truncations
  truncations-nonempty = ι (trunc zero) , zero , ≃-refl

  truncations-bounded : BoundedAbove Truncations
  truncations-bounded = x , λ { y (n , y≃) → ≤-trans (≤₁ y≃) (trunc-≤ n) }

  x≃sup : x ≃ sup Truncations truncations-nonempty truncations-bounded
  x≃sup = ≃ʳ (≤ʳ to) (sup-least Truncations truncations-nonempty truncations-bounded x
                        (proj₂ truncations-bounded))
    where
      to : ∀ {p} → L x p → L (sup Truncations truncations-nonempty truncations-bounded) p
      to {p} p∈x = ⊆ (sup-upper Truncations truncations-nonempty truncations-bounded (ι (trunc n)) (n , ≃-refl)) p<t
        where
          n : ℕ
          n = proj₁ (below-trunc p∈x)
          p<t : p <q trunc n
          p<t = proj₂ (below-trunc p∈x)

-- Conversely, every sequence of digits defines a real number in [0, 1]:
-- the supremum of its truncations 0.d₁…dₙ, which lies between the n-th
-- truncation tₙ and tₙ + 10⁻ⁿ.  (The upper bound is not strict: 0.0999…
-- and 0.1000… define the same real.)
module FromDigits (δ : ℕ → ℕ) (δ<10 : ∀ n → δ n N.< 10) where

  T : ℕ → ℚ
  T zero    = 0ℚ
  T (suc n) = T n +q nat (δ n) *q 10⁻ (suc n)

  private
    T-step : ∀ n → T n ≤q T (suc n)
    T-step n = ≤+nonneg (Q.nonneg*nonneg (0≤nat (δ n)) (Q.<⇒≤ (0<10⁻ (suc n))))

    top-step : ∀ n → T (suc n) +q 10⁻ (suc n) ≤q T n +q 10⁻ n
    top-step n = Q.≤-trans (Q.≤-reflexive (Q.≈-sym (+suc· (T n) (δ n) u′)))
                   (Q.≤-trans (Q.+-monoʳ-≤ (T n) (Q.*-monoʳ-≤-nonneg (Q.<⇒≤ (0<10⁻ (suc n))) (nat-mono-≤ (δ<10 n))))
                              (Q.≤-reflexive (+10· (T n) n)))
      where
        u′ : ℚ
        u′ = 10⁻ (suc n)

    T-mono : ∀ k n → T n ≤q T (k N.+ n)
    T-mono zero    n = Q.≤-refl
    T-mono (suc k) n = Q.≤-trans (T-mono k n) (T-step (k N.+ n))

    top-mono : ∀ k n → T (k N.+ n) +q 10⁻ (k N.+ n) ≤q T n +q 10⁻ n
    top-mono zero    n = Q.≤-refl
    top-mono (suc k) n = Q.≤-trans (top-step (k N.+ n)) (top-mono k n)

    ≤+10⁻ : ∀ n → T n ≤q T n +q 10⁻ n
    ≤+10⁻ n = ≤+nonneg (Q.<⇒≤ (0<10⁻ n))

  -- Every truncation is below every truncation plus its error.
  T≤top : ∀ m n → T m ≤q T n +q 10⁻ n
  T≤top m n = by-order (N.≤-total m n)
    where
      by-order : m N.≤ n ⊎ n N.≤ m → T m ≤q T n +q 10⁻ n
      by-order (inj₁ (k , m+k≡n)) =
        Q.≤-trans (≡.subst (λ j → T m ≤q T j) (≡.trans (N.+-comm k m) m+k≡n) (T-mono k m)) (≤+10⁻ n)
      by-order (inj₂ (k , n+k≡m)) =
        Q.≤-trans (≤+10⁻ m) (≡.subst (λ j → T j +q 10⁻ j ≤q T n +q 10⁻ n) (≡.trans (N.+-comm k n) n+k≡m) (top-mono k n))

  Digits : SetOfReals 0ℓ
  Digits y = ∃[ n ] (y ≃ ι (T n))

  digits-nonempty : NonEmpty Digits
  digits-nonempty = ι (T zero) , zero , ≃-refl

  digits-bounded : BoundedAbove Digits
  digits-bounded = ι (T zero +q 10⁻ zero) , λ { y (m , y≃) → ≤-trans (≤₁ y≃) (ι-mono-≤ (T≤top m zero)) }

  -- The real number 0.d₁d₂d₃…
  real : ℝ
  real = sup Digits digits-nonempty digits-bounded

  real-≥ : ∀ n → ι (T n) ≤ real
  real-≥ n = sup-upper Digits digits-nonempty digits-bounded (ι (T n)) (n , ≃-refl)

  real-≤ : ∀ n → real ≤ ι (T n +q 10⁻ n)
  real-≤ n = sup-least Digits digits-nonempty digits-bounded (ι (T n +q 10⁻ n))
               λ { y (m , y≃) → ≤-trans (≤₁ y≃) (ι-mono-≤ (T≤top m n)) }

------------------------------------------------------------------------
-- 5.4 ℝ is not countable
--
-- The real numbers, with equality of cuts, form a setoid (at level 1,
-- since a cut is a family of sets).

ℝ-setoid : Setoid (lsuc 0ℓ) 0ℓ
ℝ-setoid = record
  { Carrier       = ℝ
  ; _≈_           = _≃_
  ; isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }
  }

-- Cantor's nested-interval argument.  Given any list y₀, y₁, y₂, … of
-- reals, we build a decreasing sequence of rational intervals
-- [a₀, b₀] ⊇ [a₁, b₁] ⊇ … such that yₙ lies strictly outside
-- [aₙ₊₁, bₙ₊₁].  The real number d = sup {aₙ} lies in every interval,
-- hence differs from every yₙ.
--
-- To go from [a, b] to the next interval, split it at two interior
-- points a < t₁ < t₂ < b.  If t₁ < y, keep [a, t₁] (which lies below y);
-- otherwise y ≤ t₁ and we keep [t₂, b] (which lies above y).  Deciding
-- t₁ < y needs excluded middle.  Keeping a gap between t₁ and t₂ makes y
-- lie *strictly* outside the new interval in both cases.

-- Not < means ≥ (classically).
≮⇒≥ : ∀ {x y} → ¬ (x < y) → y ≤ x
≮⇒≥ {x} {y} ¬x<y = ¬¬-elim λ ¬y≤x → ¬x<y (≰⇒> ¬y≤x)

record Interval : Set where
  constructor [_,_]⟨_⟩
  field
    lo hi : ℚ
    lo<hi : lo <q hi
open Interval

private
  -- The two cutting points t₁ < t₂ of an interval.
  t₂ : Interval → ℚ
  t₂ I = Q.mid (lo I) (hi I)

  t₁ : Interval → ℚ
  t₁ I = Q.mid (lo I) (t₂ I)

  lo<t₂ : ∀ I → lo I <q t₂ I
  lo<t₂ I = proj₁ (Q.density (lo<hi I))

  t₂<hi : ∀ I → t₂ I <q hi I
  t₂<hi I = proj₂ (Q.density (lo<hi I))

  lo<t₁ : ∀ I → lo I <q t₁ I
  lo<t₁ I = proj₁ (Q.density (lo<t₂ I))

  t₁<t₂ : ∀ I → t₁ I <q t₂ I
  t₁<t₂ I = proj₂ (Q.density (lo<t₂ I))

  t₁<hi : ∀ I → t₁ I <q hi I
  t₁<hi I = Q.<-trans (t₁<t₂ I) (t₂<hi I)

  -- One step of the construction, given the decision whether t₁ < y.
  step′ : (I : Interval) (y : ℝ) → (ι (t₁ I) < y) ⊎ ¬ (ι (t₁ I) < y) → Interval
  step′ I y (inj₁ _) = [ lo I , t₁ I ]⟨ lo<t₁ I ⟩
  step′ I y (inj₂ _) = [ t₂ I , hi I ]⟨ t₂<hi I ⟩

  step : Interval → ℝ → Interval
  step I y = step′ I y (excluded-middle (ι (t₁ I) < y))

  -- The new interval is inside the old one …
  step-lo : ∀ I y d → lo I ≤q lo (step′ I y d)
  step-lo I y (inj₁ _) = Q.≤-refl
  step-lo I y (inj₂ _) = Q.<⇒≤ (lo<t₂ I)

  step-hi : ∀ I y d → hi (step′ I y d) ≤q hi I
  step-hi I y (inj₁ _) = Q.<⇒≤ (t₁<hi I)
  step-hi I y (inj₂ _) = Q.≤-refl

  -- … and y is strictly outside it: either the new right end is in
  -- (the lower part of) y, or some rational below the new left end is
  -- not.  (Stated with membership rather than with ι: comparing ι p and
  -- ι q for syntactically different p, q makes the type checker unfold
  -- both cuts, including their proof fields, which is very slow.)
  below-t₂ : ∀ I y → ¬ (ι (t₁ I) < y) → y < ι (t₂ I)
  below-t₂ I y ¬t₁<y = ≤-<-trans (≮⇒≥ ¬t₁<y) (ι-mono-< (t₁<t₂ I))

  Avoids : ℝ → Interval → Set
  Avoids y J = L y (hi J) ⊎ (Σ[ w ∈ ℚ ] (¬ L y w × w <q lo J))

  step-avoids : ∀ I y d → Avoids y (step′ I y d)
  step-avoids I y (inj₁ t₁<y)  = inj₁ (ι<⇒∈ {y} {t₁ I} t₁<y)
  step-avoids I y (inj₂ ¬t₁<y) = inj₂ (witness h , ∉x h , ∈y h)
    where
      h : y < ι (t₂ I)
      h = below-t₂ I y ¬t₁<y

module Diagonal (y : ℕ → ℝ) where

  -- The nested intervals, starting with [0, 1].
  I : ℕ → Interval
  I zero    = [ 0ℚ , 1ℚ ]⟨ Q.0<1 ⟩
  I (suc n) = step (I n) (y n)

  -- The decision taken at step n.
  decision : ∀ n → (ι (t₁ (I n)) < y n) ⊎ ¬ (ι (t₁ (I n)) < y n)
  decision n = excluded-middle (ι (t₁ (I n)) < y n)

  lo-mono : ∀ k n → lo (I n) ≤q lo (I (k N.+ n))
  lo-mono zero    n = Q.≤-refl
  lo-mono (suc k) n = Q.≤-trans (lo-mono k n) (step-lo (I (k N.+ n)) (y (k N.+ n)) (decision (k N.+ n)))

  hi-mono : ∀ k n → hi (I (k N.+ n)) ≤q hi (I n)
  hi-mono zero    n = Q.≤-refl
  hi-mono (suc k) n = Q.≤-trans (step-hi (I (k N.+ n)) (y (k N.+ n)) (decision (k N.+ n))) (hi-mono k n)

  -- Every left end is below every right end.
  lo<hi′ : ∀ n m → lo (I n) <q hi (I m)
  lo<hi′ n m = Q.≤-<-trans (lo-mono m n)
                 (Q.<-≤-trans (lo<hi (I (m N.+ n)))
                   (≡.subst (λ k → hi (I k) ≤q hi (I m)) (N.+-comm n m) (hi-mono n m)))

  -- The diagonal real: the union of the cuts of the left ends.
  d : ℝ
  d = record
    { L         = λ p → ∃[ n ] (p <q lo (I n))
    ; L-resp    = λ { p≈q (n , p<a) → n , Q.<-resp-≈ p≈q Q.≈-refl p<a }
    ; inhabited = 0ℚ -q 1ℚ , 0 , Q.below 0ℚ
    ; bounded   = hi (I 0) , λ { (n , b<a) → Q.<-irrefl (Q.<-trans b<a (lo<hi′ n 0)) }
    ; down      = λ { (n , q<a) p<q → n , Q.<-trans p<q q<a }
    ; rounded   = λ { {p} (n , p<a) → Q.mid p (lo (I n)) , proj₁ (Q.density p<a) , n , proj₂ (Q.density p<a) }
    }

  -- d lies in every interval …
  lo≤d : ∀ n → ι (lo (I n)) ≤ d
  lo≤d n = ≤ʳ λ p<a → n , p<a

  d≤hi : ∀ m → d ≤ ι (hi (I m))
  d≤hi m = ≤ʳ λ { (n , p<a) → Q.<-trans p<a (lo<hi′ n m) }

  -- … so it is none of the yₙ.
  d-differs : ∀ n → ¬ (y n ≃ d)
  d-differs n y≃d = refute (step-avoids (I n) (y n) (decision n))
    where
      refute : Avoids (y n) (I (suc n)) → ⊥
      refute (inj₁ hi∈y) = contra (⊆ (≤₁ y≃d) hi∈y)
        where
          contra : ∃[ k ] (hi (I (suc n)) <q lo (I k)) → ⊥
          contra (k , hi<lo) = Q.<-irrefl (Q.<-trans hi<lo (lo<hi′ k (suc n)))
      refute (inj₂ (w , w∉y , w<lo)) = w∉y (⊆ (≤₂ y≃d) (suc n , w<lo))

-- Every sequence of reals misses some real number …
diagonal : (y : ℕ → ℝ) → Σ[ x ∈ ℝ ] (∀ n → ¬ (y n ≃ x))
diagonal y = Diagonal.d y , Diagonal.d-differs y

-- … hence ℝ is not countable.
ℝ-uncountable : ¬ Z.Countable ℝ-setoid
ℝ-uncountable c = Diagonal.d-differs list (proj₁ (complete x)) (proj₂ (complete x))
  where
    open Z.Countable c
    x : ℝ
    x = Diagonal.d list

------------------------------------------------------------------------
-- The Continuum Hypothesis
--
-- Cantor showed that ℕ and ℝ have different cardinalities (above), and
-- asked whether there is any set of intermediate size.  The Continuum
-- Hypothesis says there is not: every subset of ℝ is either countable or
-- equinumerous with ℝ.  We state it as a type; we do not (and cannot)
-- prove it or its negation: Gödel (1940) showed that it is consistent
-- with the axioms of set theory ZFC, and Cohen (1963) that its negation
-- is consistent too.  It is independent of ZFC.

-- Two setoids are equinumerous when there are mutually inverse maps
-- between them that respect the equivalences.
record Equinumerous {a b ℓ ℓ′} (A : Setoid a ℓ) (B : Setoid b ℓ′) : Set (a Level.⊔ b Level.⊔ ℓ Level.⊔ ℓ′) where
  open Setoid A renaming (Carrier to A₀; _≈_ to _≈ᴬ_)
  open Setoid B renaming (Carrier to B₀; _≈_ to _≈ᴮ_)
  field
    to        : A₀ → B₀
    from      : B₀ → A₀
    to-cong   : ∀ {x y} → x ≈ᴬ y → to x ≈ᴮ to y
    from-cong : ∀ {x y} → x ≈ᴮ y → from x ≈ᴬ from y
    from∘to   : ∀ x → from (to x) ≈ᴬ x
    to∘from   : ∀ y → to (from y) ≈ᴮ y

-- A set of reals as a setoid: its elements, compared as reals.
subsetoid : SetOfReals 0ℓ → Setoid (lsuc 0ℓ) 0ℓ
subsetoid S = record
  { Carrier       = Σ[ x ∈ ℝ ] S x
  ; _≈_           = λ u v → proj₁ u ≃ proj₁ v
  ; isEquivalence = record { refl~ = ≃-refl ; sym~ = ≃-sym ; trans~ = ≃-trans }
  }

-- (Countable means "listed by ℕ", so the empty set is treated apart.)
ContinuumHypothesis : Set₁
ContinuumHypothesis =
  ∀ (S : SetOfReals 0ℓ) →
    ¬ NonEmpty S ⊎ Z.Countable (subsetoid S) ⊎ Equinumerous (subsetoid S) ℝ-setoid
