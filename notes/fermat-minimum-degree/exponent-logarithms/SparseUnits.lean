import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

namespace FermatSparseUnits

section
variable {k : Type*} [Field k]

theorem inversion (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    x⁻¹ / (x⁻¹ - y⁻¹) = 1 - x / (x-y) := by
  have h : x⁻¹ - y⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => hxy (inv_injective h))
  have h' := sub_ne_zero.mpr hxy
  field_simp
  ring

theorem complement (x y : k) (hx : 1 - x ≠ 0) :
    x/(x-y) = -(x/(1-x))*((1-x)/((1-x)-(1-y))) := by
  rw [show (1-x)-(1-y) = -(x-y) by ring, div_neg, neg_mul_neg]
  rw [div_mul_div_comm, mul_comm (1-x), mul_div_mul_right _ _ hx]

theorem third (x m a b c : k) (hx : x ≠ 0)
    (ha : a = m - b) (hb : b = -(x⁻¹ / (1 - x⁻¹))*c) :
    a = m + (1/(x-1))*c := by
  have e : x⁻¹ / (1 - x⁻¹) = 1 / (x-1) := by
    rw [← one_div x, ← div_self hx, div_sub_div_same, div_div_div_cancel_right₀ hx]
  rw [ha,hb,e]
  ring

/-- The logarithmic pole cancels in a sum of cotangent functions when
    the coefficients add to zero. -/
theorem cancel {ι : Type*} (s : Finset ι) (c a : ι → k) (pole : k)
    (h : ∑ i ∈ s, c i = 0) :
    ∑ i ∈ s, c i * (pole + a i) = ∑ i ∈ s, c i * a i := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, h, zero_mul, zero_add]

theorem controls (u v : k) : -((u-1)*(v-1)) = (u-1)+(v-1)-(u*v-1) := by ring

/-- The finite column test uses an invertible minor of two normalized columns. -/
theorem projective (a b c d u v : k)
    (ha : u*a+v*b=0) (hb : u*c+v*d=0) (h : a*d-b*c ≠ 0) :
    u=0 ∧ v=0 := by
  have hu : u*(a*d-b*c) = 0 := by
    calc
      _ = (u*a+v*b)*d-(u*c+v*d)*b := by ring
      _ = 0 := by rw [ha,hb]; ring
  have hv : v*(a*d-b*c) = 0 := by
    calc
      _ = a*(u*c+v*d)-c*(u*a+v*b) := by ring
      _ = 0 := by rw [ha,hb]; ring
  exact ⟨(mul_eq_zero.mp hu).resolve_right h, (mul_eq_zero.mp hv).resolve_right h⟩
end

theorem orderRatio (q : ℤ) : 2*q*(2*q-1)-2*(q*(q-1))=2*q^2 := by ring

theorem threeCusps (q t p n : ℤ) (hq : 0 < q) (hp : 100*q < p)
    (hn : n ≤ p) (ht : 3*q ≤ 4*t)
    (loss : 3*t*(p-2) ≤ 2*q*n+q*(q-1)+q^2) : False := by
  have e : 2 ≤ p := by omega
  have f : 1 ≤ q := by omega
  nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr e),
    mul_le_mul_of_nonneg_left hn hq.le, mul_lt_mul_of_pos_left hp hq]

theorem room (N J B d v gap : ℤ) (hN : 0 < N) (hj : 0 < J) (hv : 0 < v)
    (h : N = 2*J*B*3^d.toNat) (g : gap*N ≤ B*3^d.toNat*v) :
    J*N*gap < (N+1)*v := by
  have a := mul_le_mul_of_nonneg_left g hj.le
  have b := congrArg (fun z : ℤ => z*v) h
  nlinarith [mul_pos hN hv]

theorem zeroCount (p n N C d J : ℤ) (hp : 0 < p) (hN : 0 < N)
    (hn : 0 ≤ n) (hc : 0 < C) (hd : 0 < d)
    (e : J = 32*C*(d+1)) (h : n*(J*N) ≤ d*N*p) : 8*C*n < p := by
  have a : n*J ≤ d*p := by
    apply le_of_mul_le_mul_right _ hN
    linarith
  have b : 0 ≤ n*C := mul_nonneg hn hc.le
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [e] at a
  nlinarith [mul_pos hd hp, mul_nonneg b hd.le]

theorem smallSupport (n p s C b : ℤ) (hn : n ≤ C) (hs : 0 ≤ s)
    (a : 8*C*s < p) (e : 8*b ≤ p) : 4*(n*s+b) < p := by
  nlinarith [mul_le_mul_of_nonneg_right hn hs]

theorem residueSum (p s z : ℤ) (h : p ∣ z) (s1 : 3*s < p)
    (hz : 0 ≤ z) (hz' : z ≤ 3*s) : z = 0 := by
  by_contra e
  have hle := Int.le_of_dvd (show 0 < z by omega) h
  omega

#print axioms threeCusps
#print axioms zeroCount
end FermatSparseUnits
