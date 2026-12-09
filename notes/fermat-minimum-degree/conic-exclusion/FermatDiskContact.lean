import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace FermatDiskContact

/-- After scaling the parameter to valuation 1/e, every tail coefficient
of index k ≥ p lies strictly above the r-th term. -/
theorem tail_separation {p r k e : ℝ} (hp : 1 < p) (hr : 1 ≤ r)
    (hk : p ≤ k) (he : 0 < e) (hes : e < p-r) :
    (k-1)/(p-1) < (k-r)/e := by
  apply (div_lt_div_iff₀ (sub_pos.mpr hp) he).2
  have h₁ := mul_lt_mul_of_pos_left hes (by linarith : 0 < k-1)
  have h₂ := mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ r-1)
  nlinarith

/-- Over any field the derivatives of orders zero through n−1 of binomial
series with pairwise distinct exponents detect every nonzero weight vector.
The derivatives here are the falling factorials, before dividing by j!. -/
theorem first_binomial_jet {K : Type*} [Field K] {n : ℕ}
    (a w : Fin n → K) (ha : Function.Injective a) (hw : w ≠ 0) :
    ∃ j : Fin n, ∑ i, w i * (descPochhammer K j.val).eval (a i) ≠ 0 := by
  classical
  by_contra! hz
  let F : Fin n → Polynomial K := fun j => descPochhammer K j.val
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (F j).eval (a i)
  have hd : A.det ≠ 0 := by
    change (Matrix.of (fun i j => (F j).eval (a i))).det ≠ 0
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde a F
      (fun j => descPochhammer_natDegree K j.val) (fun j => monic_descPochhammer K j.val)]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ha
  exact hw (Matrix.eq_zero_of_vecMul_eq_zero hd (funext hz))

#print axioms tail_separation
#print axioms first_binomial_jet

end FermatDiskContact
