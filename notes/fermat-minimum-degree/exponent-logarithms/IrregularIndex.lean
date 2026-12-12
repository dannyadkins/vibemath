import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatIrregularIndex

open Polynomial

variable {K : Type*} [Field K]

theorem alternatives (x : K)
    (h10 : (x-1)*(2*x-1)*(390*x^2-175*x-241) = 0)
    (h16 : (x-1)*(2*x-1)*(2520*x^3+48358380*x^2-21923048*x-29652681) = 0)
    (h22 : (x-1)*(2*x-1)*(24446170980*x^3+227249218802760*x^2-
      104122497826853*x-138213998407615) = 0) : x = 1 ∨ 2*x = 1 := by
  have h : (x-1)*(2*x-1) = 0 := by
    linear_combination
      (27166962468494407758940503572880*x^2 -
        31170837290648121448129536971247021740*x -
        18492225857787308576384492710777679776)*h10 +
      (491528225231089004216955548524400*x +
        291602796017931575557138033195715)*h16 +
      (-51101918740857023558816440*x -
        30316598214195017655414660)*h22
  simpa only [mul_eq_zero,sub_eq_zero] using h

theorem cutoff (p j c k : ℤ) (hj : 3 ≤ j) (hu : j ≤ p-3)
    (hc : 2*(p-c) ≥ j+1) (hk : 0 ≤ k) (hb : k*(p-c) ≤ c) : k < p-j := by
  nlinarith [mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ p-j-1 by omega)]

theorem few (p j c k : ℤ) (hj : 3 ≤ j) (hp : p ≥ 37)
    (hc : 2*(p-c) ≥ j+1) (hk : 0 ≤ k) (hb : k*(p-c) ≤ c) : k ≤ p-9 := by
  nlinarith

/-- A multiplicative sequence is determined by its first two entries
if every even step determines the previous odd entry. -/
theorem determined (f g : ℕ → K) (j : ℕ)
    (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (mf : ∀ a, f (2*a) = f 2 * f a)
    (mg : ∀ a, g (2*a) = g 2 * g a)
    (odd : ∀ n, 4 ≤ n → n ≤ j → n%2 = 0 →
      (∀ i, 0 < i → i < n-1 → f i = g i) → f n = g n → f (n-1) = g (n-1)) :
    ∀ i, 0 < i → i < j → f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro lo hi
    by_cases hi1 : i = 1
    · exact hi1 ▸ h1
    by_cases even : i%2 = 0
    · have m : f (2*(i/2)) = g (2*(i/2)) := by
        rw [mf, mg, h2, ih (i/2) (by omega) (by omega) (by omega)]
      rwa [show 2*(i/2)=i by omega] at m
    have m : f (2*((i+1)/2)) = g (2*((i+1)/2)) := by
      rw [mf, mg, h2, ih ((i+1)/2) (by omega) (by omega) (by omega)]
    rw [show 2*((i+1)/2)=i+1 by omega] at m
    exact odd (i+1) (by omega) (by omega) (by omega)
      (fun a ha hb => ih a (by omega) ha (by omega)) m

/-- The interval supplies two more roots by doubling. -/
theorem too_many (j e : ℕ) (hj : 5 ≤ j) (ho : j%2=1)
    (he : 0 < e) (hle : e ≤ j)
    (inj : ∀ a b : ℕ, a ≤ j+3 → b ≤ j+3 → (a:K) = b → a=b)
    (roots : ∀ a : ℕ, 1 ≤ a → a < j → (a:K)^e = 1) : False := by
  classical
  let S := insert (j+3) (insert (j+1) (Finset.Icc 1 (j-1)))
  have card : S.card = j+1 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp), Nat.card_Icc]
    omega
  let T := S.image (fun a : ℕ => (a:K))
  have hT : T.card = j+1 := by
    unfold T
    rw [Finset.card_image_of_injOn,card]
    intro a ha b hb eq
    simp [S] at ha hb
    exact inj a b (by omega) (by omega) eq
  have more : ∀ n : ℕ, 1 ≤ n → n < j → ((↑(2*n):K)^e) = 1 := by
    intro n h hn
    rw [Nat.cast_mul, mul_pow, roots 2 (by omega) (by omega), roots n h hn, one_mul]
  have van : (X^e-1 : K[X]) = 0 := by
    have hdeg : (X^e-1 : K[X]).natDegree < T.card := by
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      simp only [natDegree_X_pow,natDegree_one,hT]
      omega
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _ hdeg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    simp [S] at ha
    rcases ha with h|h|⟨h1,h2⟩
    · rw [show a=2*((j+3)/2) by omega]
      exact more _ (by omega) (by omega)
    · rw [show a=2*((j+1)/2) by omega]
      exact more _ (by omega) (by omega)
    · exact roots a h1 (by omega)
  have h := congrArg (eval (0:K)) van
  simp [ne_of_gt he] at h

#print axioms alternatives
#print axioms cutoff
#print axioms few
#print axioms determined
#print axioms too_many
end FermatIrregularIndex
