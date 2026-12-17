------------------------------------------------------------------------
-- Chapter 2 — Natural numbers
--
--   2.1 Peano's axioms and infinite sets
--   2.2 Operations on natural numbers
--       2.2.1 Addition
--       2.2.2 Multiplication
--   2.3 The order relation on ℕ
--
-- The natural numbers are defined from scratch (we do not use the
-- standard library's ℕ), and every property of the operations and of the
-- order is proved here from the Peano axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Ch2Naturals where

open import Level using (Level; 0ℓ) renaming (suc to lsuc)
open import Data.Product using (Σ; Σ-syntax; ∃; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
import Agda.Builtin.Nat as Builtin
open import Agda.Builtin.FromNat using (Number; fromNat)
open import Agda.Builtin.Unit using (⊤)
open ≡-Reasoning

------------------------------------------------------------------------
-- 2.1 Peano's axioms

-- A Peano system: a set N with a distinguished element and a successor
-- function satisfying Peano's axioms.  Induction is stated for every
-- property of elements of N.
record PeanoSystem : Set₁ where
  field
    N           : Set
    zero        : N
    succ        : N → N
    succ-inj    : ∀ {m n} → succ m ≡ succ n → m ≡ n
    zero≢succ   : ∀ {n} → zero ≢ succ n
    induction   : (P : N → Set) → P zero → (∀ n → P n → P (succ n)) → ∀ n → P n

-- The natural numbers.
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

-- Numeric literals.  The standard library's ℕ (used internally by the
-- ring solver) owns Agda's built-in natural numbers, so literals such as
-- 2 are translated into our ℕ through Agda's literal overloading.
fromBuiltin : Builtin.Nat → ℕ
fromBuiltin Builtin.zero    = zero
fromBuiltin (Builtin.suc n) = suc (fromBuiltin n)

instance
  ℕ-number : Number ℕ
  ℕ-number = record { Constraint = λ _ → ⊤ ; fromNat = λ n → fromBuiltin n }

-- Everything a module needs in scope to write numeric literals for ℕ
-- (and for the number systems built on top of it): `open Literals`.
module Literals where
  open import Agda.Builtin.FromNat using (Number; fromNat) public
  open import Agda.Builtin.Unit using (⊤; tt) public
  instance
    ℕ-literals : Number ℕ
    ℕ-literals = ℕ-number

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

zero≢suc : ∀ {n} → zero ≢ suc n
zero≢suc ()

induction : (P : ℕ → Set) → P zero → (∀ n → P n → P (suc n)) → ∀ n → P n
induction P p0 ps zero    = p0
induction P p0 ps (suc n) = ps n (induction P p0 ps n)

-- ℕ is a Peano system.
ℕ-peano : PeanoSystem
ℕ-peano = record
  { N = ℕ ; zero = zero ; succ = suc
  ; succ-inj = suc-injective ; zero≢succ = zero≢suc ; induction = induction }

-- The recursion theorem: given a ∈ A and g : A → A there is a unique
-- f : ℕ → A with f 0 = a and f (suc n) = g (f n).
recursion : {A : Set} → A → (A → A) → ℕ → A
recursion a g zero    = a
recursion a g (suc n) = g (recursion a g n)

recursion-unique : {A : Set} (a : A) (g : A → A) (f : ℕ → A) →
                   f zero ≡ a → (∀ n → f (suc n) ≡ g (f n)) →
                   ∀ n → f n ≡ recursion a g n
recursion-unique a g f f0 fs zero    = f0
recursion-unique a g f f0 fs (suc n) = trans (fs n) (cong g (recursion-unique a g f f0 fs n))

------------------------------------------------------------------------
-- Infinite sets

-- The finite set with n elements.
data Fin : ℕ → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

Injective : {A B : Set} → (A → B) → Set
Injective f = ∀ {x y} → f x ≡ f y → x ≡ y

Surjective : {A B : Set} → (A → B) → Set
Surjective {B = B} f = ∀ (b : B) → ∃[ a ] (f a ≡ b)

-- A set is finite when it is in bijection with some Fin n; here we use
-- the injective half, which is what matters for infinitude.
record _↪_ (A B : Set) : Set where
  field
    to        : A → B
    injective : Injective to

Finite : Set → Set
Finite A = ∃[ n ] (A ↪ Fin n)

Infinite : Set → Set
Infinite A = ¬ Finite A

private
  fsuc-injective : ∀ {n} {i j : Fin n} → fsuc i ≡ fsuc j → i ≡ j
  fsuc-injective refl = refl

  -- Remove a value from Fin (suc n): every value other than `p` is mapped
  -- injectively into Fin n.
  punchOut : ∀ {n} {p q : Fin (suc n)} → p ≢ q → Fin n
  punchOut {_}     {fzero}  {fzero}  p≢q = ⊥-elim (p≢q refl)
  punchOut {_}     {fzero}  {fsuc q} p≢q = q
  punchOut {suc n} {fsuc p} {fzero}  p≢q = fzero
  punchOut {suc n} {fsuc p} {fsuc q} p≢q = fsuc (punchOut (λ e → p≢q (cong fsuc e)))

  punchOut-injective : ∀ {n} {p q r : Fin (suc n)} (p≢q : p ≢ q) (p≢r : p ≢ r) →
                       punchOut p≢q ≡ punchOut p≢r → q ≡ r
  punchOut-injective {_}     {fzero}  {fzero}  {_}      p≢q _   _ = ⊥-elim (p≢q refl)
  punchOut-injective {_}     {fzero}  {_}      {fzero}  _   p≢r _ = ⊥-elim (p≢r refl)
  punchOut-injective {_}     {fzero}  {fsuc q} {fsuc r} _   _   e = cong fsuc e
  punchOut-injective {suc n} {fsuc p} {fzero}  {fzero}  _   _   _ = refl
  punchOut-injective {suc n} {fsuc p} {fzero}  {fsuc r} _   _   ()
  punchOut-injective {suc n} {fsuc p} {fsuc q} {fzero}  _   _   ()
  punchOut-injective {suc n} {fsuc p} {fsuc q} {fsuc r} p≢q p≢r e =
    cong fsuc (punchOut-injective (λ x → p≢q (cong fsuc x)) (λ x → p≢r (cong fsuc x))
                                  (fsuc-injective e))

-- The pigeonhole principle: there is no injection Fin (suc n) → Fin n.
pigeonhole : ∀ n (f : Fin (suc n) → Fin n) → ¬ Injective f
pigeonhole zero    f inj with f fzero
... | ()
pigeonhole (suc n) f inj = pigeonhole n g g-inj
  where
    f0≢fsuc : ∀ i → f fzero ≢ f (fsuc i)
    f0≢fsuc i e with inj e
    ... | ()
    g : Fin (suc n) → Fin n
    g i = punchOut (f0≢fsuc i)
    g-inj : Injective g
    g-inj e = fsuc-injective (inj (punchOut-injective (f0≢fsuc _) (f0≢fsuc _) e))

-- The first n natural numbers, as an injection Fin n → ℕ.
toℕ : ∀ {n} → Fin n → ℕ
toℕ fzero    = zero
toℕ (fsuc i) = suc (toℕ i)

toℕ-injective : ∀ {n} {i j : Fin n} → toℕ i ≡ toℕ j → i ≡ j
toℕ-injective {_} {fzero}  {fzero}  _ = refl
toℕ-injective {_} {fsuc i} {fsuc j} e = cong fsuc (toℕ-injective (suc-injective e))

-- ℕ is infinite: it does not inject into any finite set.
ℕ-infinite : Infinite ℕ
ℕ-infinite (n , record { to = f ; injective = inj }) =
  pigeonhole n (λ i → f (toℕ i)) (λ e → toℕ-injective (inj e))

-- ℕ is Dedekind-infinite: it is in bijection with a proper subset of
-- itself, via the successor, which is injective but not surjective.
ℕ-dedekind-infinite : Injective suc × ¬ Surjective suc
ℕ-dedekind-infinite = suc-injective , λ surj → zero≢suc (sym (proj₂ (surj zero)))

------------------------------------------------------------------------
-- 2.2.1 Addition

infixl 6 _+_
_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

+-identityˡ : ∀ n → zero + n ≡ n
+-identityˡ n = refl

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-cancelˡ : ∀ k {m n} → k + m ≡ k + n → m ≡ n
+-cancelˡ zero    e = e
+-cancelˡ (suc k) e = +-cancelˡ k (suc-injective e)

+-cancelʳ : ∀ k {m n} → m + k ≡ n + k → m ≡ n
+-cancelʳ k {m} {n} e = +-cancelˡ k (trans (+-comm k m) (trans e (+-comm n k)))

-- No number is the successor of a sum that contains it: m + suc k ≢ m.
m+1+k≢m : ∀ m k → m + suc k ≢ m
m+1+k≢m zero    k ()
m+1+k≢m (suc m) k e = m+1+k≢m m k (suc-injective e)

+-zero-inv : ∀ {m n} → m + n ≡ zero → m ≡ zero × n ≡ zero
+-zero-inv {zero} {zero} _ = refl , refl

------------------------------------------------------------------------
-- 2.2.2 Multiplication

infixl 7 _*_
_*_ : ℕ → ℕ → ℕ
zero  * n = zero
suc m * n = n + m * n

*-zeroˡ : ∀ n → zero * n ≡ zero
*-zeroˡ n = refl

*-zeroʳ : ∀ n → n * zero ≡ zero
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-identityˡ : ∀ n → 1 * n ≡ n
*-identityˡ n = +-identityʳ n

*-identityʳ : ∀ n → n * 1 ≡ n
*-identityʳ zero    = refl
*-identityʳ (suc n) = cong suc (*-identityʳ n)

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n = cong suc (begin
  n + m * suc n     ≡⟨ cong (n +_) (*-suc m n) ⟩
  n + (m + m * n)   ≡⟨ sym (+-assoc n m (m * n)) ⟩
  (n + m) + m * n   ≡⟨ cong (_+ m * n) (+-comm n m) ⟩
  (m + n) + m * n   ≡⟨ +-assoc m n (m * n) ⟩
  m + (n + m * n)   ∎)

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

*-distribʳ-+ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ-+ zero    n p = refl
*-distribʳ-+ (suc m) n p = trans (cong (p +_) (*-distribʳ-+ m n p)) (sym (+-assoc p (m * p) (n * p)))

*-distribˡ-+ : ∀ m n p → m * (n + p) ≡ m * n + m * p
*-distribˡ-+ m n p = begin
  m * (n + p)     ≡⟨ *-comm m (n + p) ⟩
  (n + p) * m     ≡⟨ *-distribʳ-+ n p m ⟩
  n * m + p * m   ≡⟨ cong₂ _+_ (*-comm n m) (*-comm p m) ⟩
  m * n + m * p   ∎

*-assoc : ∀ m n p → (m * n) * p ≡ m * (n * p)
*-assoc zero    n p = refl
*-assoc (suc m) n p = trans (*-distribʳ-+ n (m * n) p) (cong (n * p +_) (*-assoc m n p))

-- ℕ has no zero divisors.
*-zero-inv : ∀ m n → m * n ≡ zero → m ≡ zero ⊎ n ≡ zero
*-zero-inv zero    n       _ = inj₁ refl
*-zero-inv (suc m) zero    _ = inj₂ refl
*-zero-inv (suc m) (suc n) ()

------------------------------------------------------------------------
-- 2.3 The order relation on ℕ

infix 4 _≤_ _<_ _≥_ _>_

-- m ≤ n when n is obtained from m by adding some natural number.
_≤_ : ℕ → ℕ → Set
m ≤ n = ∃[ k ] (m + k ≡ n)

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

_≥_ : ℕ → ℕ → Set
m ≥ n = n ≤ m

_>_ : ℕ → ℕ → Set
m > n = n < m

≤-refl : ∀ {n} → n ≤ n
≤-refl {n} = zero , +-identityʳ n

≤-trans : ∀ {m n p} → m ≤ n → n ≤ p → m ≤ p
≤-trans {m} (k , refl) (l , refl) = k + l , sym (+-assoc m k l)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym {m} (k , refl) (l , e) = sym (trans (cong (m +_) k≡0) (+-identityʳ m))
  where
    k+l≡0 : k + l ≡ zero
    k+l≡0 = +-cancelˡ m (trans (sym (+-assoc m k l)) (trans e (sym (+-identityʳ m))))
    k≡0 : k ≡ zero
    k≡0 = proj₁ (+-zero-inv {k} {l} k+l≡0)

z≤n : ∀ {n} → zero ≤ n
z≤n {n} = n , refl

s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n
s≤s (k , e) = k , cong suc e

s≤s⁻¹ : ∀ {m n} → suc m ≤ suc n → m ≤ n
s≤s⁻¹ (k , e) = k , suc-injective e

n≤1+n : ∀ n → n ≤ suc n
n≤1+n n = 1 , trans (+-suc n zero) (cong suc (+-identityʳ n))

n<1+n : ∀ n → n < suc n
n<1+n n = ≤-refl

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ {m} m<n = ≤-trans (n≤1+n m) m<n

<-irrefl : ∀ {n} → ¬ (n < n)
<-irrefl {n} (k , e) = m+1+k≢m n k (trans (+-suc n k) e)

<-trans : ∀ {m n p} → m < n → n < p → m < p
<-trans m<n n<p = ≤-trans m<n (<⇒≤ n<p)

≤-<-trans : ∀ {m n p} → m ≤ n → n < p → m < p
≤-<-trans m≤n n<p = ≤-trans (s≤s m≤n) n<p

<-≤-trans : ∀ {m n p} → m < n → n ≤ p → m < p
<-≤-trans m<n n≤p = ≤-trans m<n n≤p

-- Trichotomy: exactly one of m < n, m = n, m > n holds.
data Tri (m n : ℕ) : Set where
  tri< : m < n → Tri m n
  tri≈ : m ≡ n → Tri m n
  tri> : m > n → Tri m n

compare : ∀ m n → Tri m n
compare zero    zero    = tri≈ refl
compare zero    (suc n) = tri< (s≤s z≤n)
compare (suc m) zero    = tri> (s≤s z≤n)
compare (suc m) (suc n) with compare m n
... | tri< m<n = tri< (s≤s m<n)
... | tri≈ m≡n = tri≈ (cong suc m≡n)
... | tri> m>n = tri> (s≤s m>n)

≤-total : ∀ m n → m ≤ n ⊎ n ≤ m
≤-total m n with compare m n
... | tri< m<n = inj₁ (<⇒≤ m<n)
... | tri≈ refl = inj₁ ≤-refl
... | tri> m>n = inj₂ (<⇒≤ m>n)

≤⇒¬> : ∀ {m n} → m ≤ n → ¬ (n < m)
≤⇒¬> m≤n n<m = <-irrefl (≤-<-trans m≤n n<m)

¬<⇒≥ : ∀ {m n} → ¬ (m < n) → n ≤ m
¬<⇒≥ {m} {n} ¬m<n with compare m n
... | tri< m<n = ⊥-elim (¬m<n m<n)
... | tri≈ refl = ≤-refl
... | tri> m>n = <⇒≤ m>n

-- There is no natural number strictly between n and n + 1.
discrete : ∀ {m n} → n < m → m < suc n → ⊥
discrete n<m m<1+n = <-irrefl (<-≤-trans n<m (s≤s⁻¹ m<1+n))

-- Decidable equality and decidable order.
_≟_ : (m n : ℕ) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no λ ()
suc m ≟ zero  = no λ ()
suc m ≟ suc n with m ≟ n
... | yes refl = yes refl
... | no  m≢n  = no λ e → m≢n (suc-injective e)

_≤?_ : (m n : ℕ) → Dec (m ≤ n)
m ≤? n with compare m n
... | tri< m<n = yes (<⇒≤ m<n)
... | tri≈ refl = yes ≤-refl
... | tri> m>n = no (λ m≤n → ≤⇒¬> m≤n m>n)

_<?_ : (m n : ℕ) → Dec (m < n)
m <? n = suc m ≤? n

-- Compatibility of the order with the operations.
+-monoʳ-≤ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-monoʳ-≤ k {m} (l , refl) = l , +-assoc k m l

+-monoˡ-≤ : ∀ k {m n} → m ≤ n → m + k ≤ n + k
+-monoˡ-≤ k {m} {n} m≤n = subst₂ _≤_ (+-comm k m) (+-comm k n) (+-monoʳ-≤ k m≤n)
  where open import Relation.Binary.PropositionalEquality using (subst₂)

+-mono-≤ : ∀ {m m′ n n′} → m ≤ m′ → n ≤ n′ → m + n ≤ m′ + n′
+-mono-≤ {m} {m′} {n} {n′} m≤m′ n≤n′ = ≤-trans (+-monoˡ-≤ n m≤m′) (+-monoʳ-≤ m′ n≤n′)

+-monoʳ-< : ∀ k {m n} → m < n → k + m < k + n
+-monoʳ-< k {m} m<n = subst (_≤ _) (+-suc k m) (+-monoʳ-≤ k m<n)

+-cancelˡ-≤ : ∀ k {m n} → k + m ≤ k + n → m ≤ n
+-cancelˡ-≤ k {m} (l , e) = l , +-cancelˡ k (trans (sym (+-assoc k m l)) e)

+-cancelˡ-< : ∀ k {m n} → k + m < k + n → m < n
+-cancelˡ-< k {m} k+m<k+n = +-cancelˡ-≤ k (subst (_≤ _) (sym (+-suc k m)) k+m<k+n)

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n m n = n , refl

*-monoʳ-≤ : ∀ k {m n} → m ≤ n → k * m ≤ k * n
*-monoʳ-≤ k {m} (l , refl) = k * l , sym (*-distribˡ-+ k m l)

*-monoˡ-≤ : ∀ k {m n} → m ≤ n → m * k ≤ n * k
*-monoˡ-≤ k {m} {n} m≤n = subst₂ _≤_ (*-comm k m) (*-comm k n) (*-monoʳ-≤ k m≤n)
  where open import Relation.Binary.PropositionalEquality using (subst₂)

*-mono-≤ : ∀ {m m′ n n′} → m ≤ m′ → n ≤ n′ → m * n ≤ m′ * n′
*-mono-≤ {m} {m′} {n} {n′} m≤m′ n≤n′ = ≤-trans (*-monoˡ-≤ n m≤m′) (*-monoʳ-≤ m′ n≤n′)

-- Multiplication by a positive number is strictly monotone and cancellable.
*-monoʳ-< : ∀ k {m n} → m < n → suc k * m < suc k * n
*-monoʳ-< k {m} {n} m<n = <-≤-trans step (*-monoʳ-≤ (suc k) m<n)
  where
    -- suc k * m < suc k * suc m = suc k + suc k * m
    step : suc k * m < suc k * suc m
    step = subst (suc (suc k * m) ≤_) (sym (*-suc (suc k) m))
                 (s≤s (k , +-comm (suc k * m) k))

*-cancelˡ-≡ : ∀ k {m n} → suc k * m ≡ suc k * n → m ≡ n
*-cancelˡ-≡ k {m} {n} e with compare m n
... | tri< m<n = ⊥-elim (<-irrefl (subst (_< suc k * n) e (*-monoʳ-< k m<n)))
... | tri≈ m≡n = m≡n
... | tri> m>n = ⊥-elim (<-irrefl (subst (suc k * n <_) e (*-monoʳ-< k m>n)))

*-cancelˡ-≤ : ∀ k {m n} → suc k * m ≤ suc k * n → m ≤ n
*-cancelˡ-≤ k {m} {n} km≤kn = ¬<⇒≥ λ n<m → ≤⇒¬> km≤kn (*-monoʳ-< k n<m)

------------------------------------------------------------------------
-- Truncated subtraction: m ∸ n is the k with n + k = m when n ≤ m.

infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
m     ∸ zero  = m
zero  ∸ suc n = zero
suc m ∸ suc n = m ∸ n

m+[n∸m]≡n : ∀ {m n} → m ≤ n → m + (n ∸ m) ≡ n
m+[n∸m]≡n {zero}  {n}     _  = refl
m+[n∸m]≡n {suc m} {zero}  (k , ())
m+[n∸m]≡n {suc m} {suc n} le = cong suc (m+[n∸m]≡n (s≤s⁻¹ le))

------------------------------------------------------------------------
-- Strong induction and the well-ordering principle

-- Course-of-values induction: to prove P n it suffices to prove it
-- assuming P m for every m < n.
strong-induction : (P : ℕ → Set) → (∀ n → (∀ m → m < n → P m) → P n) → ∀ n → P n
strong-induction P step n = step n (below n)
  where
    below : ∀ n m → m < n → P m
    below zero    m (k , ())
    below (suc n) m m<1+n with compare m n
    ... | tri< m<n = below n m m<n
    ... | tri≈ refl = step m (below m)
    ... | tri> m>n = ⊥-elim (discrete m>n m<1+n)

-- Bounded search: either some m < n satisfies a decidable P, or none does.
search-below : (P : ℕ → Set) → (∀ n → Dec (P n)) → ∀ n →
               (∃[ m ] (m < n × P m)) ⊎ (∀ m → m < n → ¬ P m)
search-below P dec zero    = inj₂ λ m m<0 _ → ≤⇒¬> z≤n m<0
search-below P dec (suc n) with search-below P dec n
... | inj₁ (m , m<n , pm) = inj₁ (m , <-trans m<n (n<1+n n) , pm)
... | inj₂ none with dec n
...   | yes pn = inj₁ (n , n<1+n n , pn)
...   | no ¬pn = inj₂ λ m m<1+n pm → case compare m n of λ
          { (tri< m<n) → none m m<n pm
          ; (tri≈ refl) → ¬pn pm
          ; (tri> m>n) → discrete m>n m<1+n }
  where
    case_of_ : {A B : Set} → A → (A → B) → B
    case x of f = f x

-- The well-ordering principle: every non-empty decidable set of natural
-- numbers has a least element.  (For arbitrary subsets this requires
-- excluded middle; the subsets used in the book are decidable.)
Least : (ℕ → Set) → ℕ → Set
Least P n = P n × (∀ m → P m → n ≤ m)

well-ordering : (P : ℕ → Set) → (∀ n → Dec (P n)) → ∃[ n ] P n → ∃[ n ] Least P n
well-ordering P dec (n , pn) = strong-induction Q step n pn
  where
    Q : ℕ → Set
    Q n = P n → ∃[ m ] Least P m
    step : ∀ n → (∀ m → m < n → Q m) → Q n
    step n ih pn with search-below P dec n
    ... | inj₁ (m , m<n , pm) = ih m m<n pm
    ... | inj₂ none = n , pn , λ m pm → ¬<⇒≥ (λ m<n → none m m<n pm)

------------------------------------------------------------------------
-- ℕ is a commutative semiring
--
-- Packaging the laws proved above as a standard-library structure gives
-- access to its ring solver, which later chapters use to check the
-- (many) polynomial identities between natural numbers that appear when
-- working with representatives of integers and rationals.

module Semiring where
  open import Algebra.Bundles using (CommutativeSemiring)
  open import Algebra.Structures {A = ℕ} _≡_
    using (IsMagma; IsSemigroup; IsMonoid; IsCommutativeMonoid)
  open import Algebra.Structures.Biased {A = ℕ} _≡_
    using (IsCommutativeSemiringʳ; isCommutativeSemiringʳ)
  import Relation.Binary.PropositionalEquality as ≡

  private
    magma : ∀ (_∙_ : ℕ → ℕ → ℕ) → IsMagma _∙_
    magma _∙_ = record { isEquivalence = ≡.isEquivalence ; ∙-cong = cong₂ _∙_ }

    +-isCommutativeMonoid : IsCommutativeMonoid _+_ 0
    +-isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record { isMagma = magma _+_ ; assoc = +-assoc }
        ; identity    = +-identityˡ , +-identityʳ }
      ; comm = +-comm }

    *-isCommutativeMonoid : IsCommutativeMonoid _*_ 1
    *-isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record { isMagma = magma _*_ ; assoc = *-assoc }
        ; identity    = *-identityˡ , *-identityʳ }
      ; comm = *-comm }

  ℕ-commutativeSemiring : CommutativeSemiring 0ℓ 0ℓ
  ℕ-commutativeSemiring = record
    { Carrier = ℕ ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; 0# = 0 ; 1# = 1
    ; isCommutativeSemiring = isCommutativeSemiringʳ record
        { +-isCommutativeMonoid = +-isCommutativeMonoid
        ; *-isCommutativeMonoid = *-isCommutativeMonoid
        ; distribˡ = *-distribˡ-+
        ; zeroʳ    = *-zeroʳ } }

-- The solver for equations between polynomials over ℕ.
import Algebra.Solver.Ring.NaturalCoefficients.Default as NC
module ℕ-Solver = NC Semiring.ℕ-commutativeSemiring

-- Arities for `solve`.  They are built-in natural numbers; since numeric
-- literals denote our ℕ, the arities are given as closed constants, so
-- that the solver's types reduce immediately during elaboration.
module Arity where
  open import Data.Nat.Base using () renaming (zero to z; suc to s)
  import Data.Nat.Base as B
  #1 #2 #3 #4 #5 #6 #7 #8 #9 #10 : B.ℕ
  #1 = s z
  #2 = s #1
  #3 = s #2
  #4 = s #3
  #5 = s #4
  #6 = s #5
  #7 = s #6
  #8 = s #7
  #9 = s #8
  #10 = s #9
