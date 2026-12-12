import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatFourth

/-- After canceling the coordinate at k=2, the other summands
are deeper. The missing graded piece then kills coordinate three. -/
theorem missing_three {M : Type*} [AddCommGroup M] {F H : AddSubgroup M}
    (desc : H ≤ F) (x y : M) (hx : x ∈ F) (hy : y ∈ H)
    (gap : x + y ∈ F → x + y ∈ H) : x ∈ H := by
  simpa using H.sub_mem (gap (F.add_mem hx (desc hy))) hy

/-- Subtraction of a global reference with a nonzero second coordinate
gives a linear condition on the two coordinates of every digit. -/
theorem fourth_row {K : Type*} [Field K] (a b x y : K) (ha : a ≠ 0)
    (gap : ∀ u : K, x - u*a = 0 → y - u*b = 0) :
    a*y-b*x=0 := by
  have eq := gap (x/a) (by rw [div_mul_cancel₀ x ha, sub_self])
  rw [sub_eq_zero.mp eq, ← mul_assoc, mul_div_cancel₀ _ ha, mul_comm x b, sub_self]

/-- The recursion for the implicit power series at digit n. -/
theorem correction_degree (p n j s : ℕ) (hj : 2 ≤ j) (hs : s+j ≤ n+1) :
    p + (2*s+j)*p ≤ (2*n+1)*p := by
  rw [← one_add_mul]
  exact Nat.mul_le_mul_right p (by omega)

/-- Even the largest integrated index at order n ≥ 2 loses less than
n factors of p from its denominator. -/
theorem integration_bound (p n : ℕ) (hp : 11 ≤ p) (hn : 2 ≤ n) :
    (2*n+1)*p < p^n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
    rw [pow_succ]
    have a : 2*(n+1)+1 ≤ (2*n+1)*p := by nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right p a)
        (Nat.mul_lt_mul_of_pos_right ih (by omega))

/-- Projective inverse to 71st powering in the cubic case. -/
theorem inverse_cube {M : Type*} [CommMonoid M] (x : M) :
    (x^63130559804138)^71 =
    x * (x^(9765625^2+9765625+1))^47 := by
  rw [← pow_mul, ← pow_mul, ← pow_succ']
  rfl

theorem inverse_pair {M : Type*} [CommMonoid M] (x : M) :
    (x^4814041)^71 = x * (x^(9765625+1))^35 := by
  rw [← pow_mul, ← pow_mul, ← pow_succ']

variable {K : Type*} [Field K]

/-- The conjugates of a + b θ + c θ² with θ³=d. -/
theorem cubic_coords (a b c θ d w : K) (hd : θ^3=d) (hw : w^2+w+1=0) :
    let x := a+b*θ+c*θ^2
    let y := a+b*θ*w-c*θ^2*(1+w)
    let z := a-b*θ*(1+w)+c*θ^2*w
    x+y+z=3*a ∧ x*y+y*z+z*x=3*(a^2-d*b*c) ∧
      x*y*z=a^3+d*b^3+d^2*c^3-3*d*a*b*c := by
  dsimp
  subst d
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination -(b*θ-c*θ^2)^2 * hw
  · linear_combination -(a+b*θ+c*θ^2)*(b*θ-c*θ^2)^2 * hw

#print axioms missing_three
#print axioms fourth_row
#print axioms correction_degree
#print axioms integration_bound
#print axioms inverse_cube
#print axioms inverse_pair
#print axioms cubic_coords

end FermatFourth
