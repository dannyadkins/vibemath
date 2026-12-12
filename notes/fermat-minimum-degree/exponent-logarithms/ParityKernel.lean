import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatParityKernel

open Polynomial Finset

/-- The Laurent logarithmic derivative, if rational, would give these
two polynomials after clearing denominators. -/
theorem noRational {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    A^2 + A*B ≠ X*B^2 := by
  intro h
  have hA : A ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h
    exact mul_ne_zero X_ne_zero (pow_ne_zero 2 hB) h.symm
  have deg := congrArg Polynomial.natDegree h
  rw [natDegree_X_mul (pow_ne_zero 2 hB), natDegree_pow] at deg
  have hprod := natDegree_mul hA hB
  by_cases hab : B.natDegree < A.natDegree
  · have ht : (A*B).natDegree < (A^2).natDegree := by
      rw [hprod, natDegree_pow]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt ht, natDegree_pow] at deg
    omega
  · have hc := natDegree_add_le (A^2) (A*B)
    rw [natDegree_pow, hprod, deg] at hc
    omega

section
variable {K : Type*} [Field K]

/-- A triangular row expansion against the parity of the lag gives a
single recursion on arbitrary finite combinations of the even columns. -/
theorem combine {m n : ℕ} (u : Fin m → K) (F : Fin m → Fin n → K)
    (A : Fin n → K) (d : K) (j : Fin n)
    (h : ∀ i, ∑ k, A k * F i k = d * F i j) :
    ∑ k, A k * (∑ i, u i * F i k) = d * (∑ i, u i * F i j) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = u i * ∑ k, A k * F i k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [h i]; ring

/-- Scaling an entry by its lag ratio removes the factorial. -/
theorem lag (u v f e : K) (hv : v ≠ 0) (h : u / v = f*e) :
    u = f*e*v := (div_eq_iff hv).mp h

theorem normalized (a : K) (h : a ≠ 0) (n k : ℤ) (x : K) :
    x / a^n = a^(-k)*(x / a^(n-k)) := by
  rw [← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]
  rw [mul_comm (a^(-k)) x, mul_assoc, ← zpow_add₀ h]
  congr 2
  omega
end

theorem losses (p C K L M H h : Int) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hh : h ≤ H) (size : 2*(2*H + K + M) ≤ p+2*C-1)
    (excess : 2*p < 2*(4*H + 2*M-L)+3*K+10)
    (failure : p ≤ 4*h+2*K+2*M-10) :
    2*L + K < 4*C+8 ∧
    10-2*K-2*M ≤ 4*h-p ∧ 4*h-p ≤ 2*C-1 := by omega

theorem mass (H s : Int) (hH : 1 ≤ H) (hs : 1 ≤ s) (bound : s ≤ H) :
    s ≤ H * min (2*s) 7 := by
  have h : 1 ≤ min (2*s) 7 := by omega
  nlinarith

#print axioms noRational
#print axioms combine
end FermatParityKernel
