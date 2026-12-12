import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatSix

/-- If p divides the integrated index, the degree in the first formal
variable is at least p-1. -/
theorem first_cost (p a b : ℕ) (hp : 2 ≤ p) (hd : p ∣ 1+a+p*b) :
    p-1 ≤ a := by
  have ha : p ∣ 1+a := (Nat.dvd_add_iff_left (dvd_mul_right p b)).mpr hd
  have := Nat.le_of_dvd (by omega : 0 < 1+a) ha
  omega

/-- The only ways a denominator can exhaust the entire degree budget
are integration at p and p². -/
theorem integration_cases (p a b h : ℕ) (hp : 5 ≤ p) (hh : 0 < h)
    (hd : p^h ∣ 1+a+p*b) (hc : a+b ≤ (p-1)*h) :
    (h=1 ∧ a=p-1 ∧ b=0) ∨ (h=2 ∧ a=p-1 ∧ b=p-1) := by
  have hl : p^h ≤ 1+a+p*b := Nat.le_of_dvd (by omega) hd
  have ha : p-1 ≤ a := first_cost p a b (by omega)
    (dvd_trans (dvd_pow_self p (by omega : h ≠ 0)) hd)
  have h₁ : (p-1)*h + h = p*h := by
    rw [← Nat.succ_mul, show (p-1).succ=p by omega]
  have h₂ := Nat.mul_le_mul_left p hc
  have h₃ := Nat.mul_le_mul_left (p-1) ha
  have h₄ : p-1+1=p := by omega
  have hu : 1+a+p*b ≤ p + p*(p-1)*(h-1) := by
    have h₅ : h-1+1=h := by omega
    have t := congrArg (fun x => p*(p-1)*x) h₅
    have f := congrArg (fun x => x*a) h₄
    have g := congrArg (fun x => x*(p-1)) h₄
    nlinarith
  by_cases he : h ≤ 2
  · interval_cases h
    · omega
    · right
      have : a ≤ p-1 := by
        by_contra! hx
        have := Nat.mul_le_mul_left (p-1) (show p ≤ a by omega)
        nlinarith
      have hb : p-1 ≤ b := by
        by_contra! hx
        have := Nat.mul_le_mul_left p (show b+2 ≤ p by omega)
        nlinarith
      omega
  · have sep : ∀ j : ℕ, 3 ≤ j → p+p*(p-1)*(j-1) < p^j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        have hh₁ := Nat.mul_le_mul_right (p*p) hp
        nlinarith
      | succ j hj ih =>
        have hmul := Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < p)
        have aux := Nat.mul_le_mul_left (p*(p-1)*(j-1)) (show 1 ≤ p by omega)
        have ha₁ := congrArg (fun x => x*p) h₄
        have ha₂ := congrArg (fun x => p*(p-1)*x) (show (j+1-1)=j-1+1 by omega)
        dsimp at ha₁ ha₂
        rw [pow_succ, Nat.add_sub_cancel]
        nlinarith
    exact False.elim (by have := sep h (by omega); omega)

/-- The odd terms above the linear one cannot affect the two Kummer
digits, even after the loss from division by the integration index. -/
theorem endpoint_bound (g k j loss : ℕ) (hg : 14 < g) (hk : k ≤ 6)
    (hj : 3 ≤ j) (hs : loss=0 ∨ 2*g+1 ≤ j) (hl : loss ≤ j-1) :
    2*g-k-1+loss < j*(g-k-1) := by
  rcases hs with hs|hs
  · have := Nat.mul_le_mul_right (g-k-1) hj
    omega
  · have := Nat.mul_le_mul_left j (show 8 ≤ g-k-1 by omega)
    omega

/-- Eliminate the common unknown from the two second-descent equations. -/
theorem same_slope {K : Type*} [Field K] (a b A x y : K) (hb : b ≠ 0)
    (ref : a + b*A = 0) (test : a*x+b*y=0) : y = A*x := by
  apply mul_left_cancel₀ hb
  linear_combination test - x * ref

#print axioms first_cost
#print axioms integration_cases
#print axioms endpoint_bound
#print axioms same_slope

end FermatSix
