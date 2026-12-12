import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset Matrix

namespace FermatQuarterDet

section
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

/-- The error columns can have arbitrary degree. Modulo the product of
the node factors, all of them have degree below the size of the matrix. -/
theorem remainder {n : ℕ} (v : Fin (n+1) → R) (g : R[X]) :
    ∃ r : R[X], r.natDegree < n+1 ∧ ∀ i, r.eval (v i) = g.eval (v i) := by
  let W : R[X] := ∏ i, (X - C (v i))
  have hw : W.Monic := monic_prod_X_sub_C v univ
  have deg : W.natDegree = n+1 := by simp [W]
  have hn : W ≠ 1 := by
    intro h
    simp [h] at deg
  refine ⟨g %ₘ W, (natDegree_modByMonic_lt g hw hn).trans_eq deg, ?_⟩
  intro i
  have hz : W.eval (v i) = 0 := by
    unfold W
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have h := congrArg (Polynomial.eval (v i)) (modByMonic_add_div g W)
  simpa [eval_add, eval_mul, hz] using h

/-- Factor the determinant as Vandermonde times a scalar reducing to one.
The reduction applies to the quotient, even when every node reduces to one. -/
theorem perturbed {n : ℕ} (v : Fin (n+1) → R) (φ : R →+* S) (zero : φ 2 = 0)
    (g : Fin (n+1) → R[X]) :
    ∃ u : R, φ u = 1 ∧
      (Matrix.of (fun i j : Fin (n+1) =>
        (descPochhammer R j.val).eval (v i) + 2 * (g j).eval (v i))).det =
        (vandermonde v).det * u := by
  choose r hr hv using fun j => remainder v (g j)
  let P : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    Matrix.of fun i j => (descPochhammer R j.val).coeff i.val
  let E : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    Matrix.of fun i j => (r j).coeff i.val
  have hp : P.det = 1 :=
    det_matrixOfPolynomials (fun j : Fin (n+1) => descPochhammer R j.val)
      (fun j => descPochhammer_natDegree R j.val) (fun j => monic_descPochhammer R j.val)
  refine ⟨(P + (2:R) • E).det, ?_, ?_⟩
  · have hmap : (P + (2:R) • E).map φ = P.map φ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul, zero, zero_mul, add_zero]
    change φ.mapMatrix (P + (2:R) • E) = φ.mapMatrix P at hmap
    rw [φ.map_det, hmap, ← φ.map_det, hp, map_one]
  · rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_smul]
    have hP := eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v
      (fun j : Fin (n+1) => descPochhammer R j.val)
      (fun j => (descPochhammer_natDegree R j.val).le)
    change _ = vandermonde v * P at hP
    rw [← hP]
    congr 1
    ext i j
    have hE : (vandermonde v * E) i j = (r j).eval (v i) := by
      rw [Matrix.mul_apply]
      simp only [E, Matrix.of_apply, Matrix.vandermonde_apply]
      rw [Polynomial.eval, eval₂_eq_sum]
      have hs : (r j).support ⊆ range (n+1) := supp_subset_range (hr j)
      rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i)^k)) hs,
        ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp [mul_comm]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hE, hv]

theorem nonsingular [Nontrivial S] {n : ℕ} (v : Fin (n+1) → R) (hv : Function.Injective v)
    (φ : R →+* S) (zero : φ 2 = 0) (g : Fin (n+1) → R[X]) :
    (Matrix.of (fun i j : Fin (n+1) =>
        (descPochhammer R j.val).eval (v i) + 2 * (g j).eval (v i))).det ≠ 0 := by
  obtain ⟨u, hu, h⟩ := perturbed v φ zero g
  rw [h]
  apply mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hv)
  intro hz
  simp [hz] at hu
end

theorem loss (p C K M H : Int) (_hk : 0 ≤ K) (hm : 0 ≤ M)
    (cost : 2*p < 2*(4*H-14+M)+3*K+10)
    (size : 2*(2*H+K+M) ≤ p+2*C-1) :
    K+2*M < 4*C-20 ∧ K < 4*C ∧ 2*K+M < 8*C := by omega

theorem offset (p C K M H h : Int) (hC : 16 ≤ C)
    (hk : 0 ≤ K) (hm : 0 ≤ M) (hh : h ≤ H)
    (old : K+2*M < 4*C-20) (cost : p ≤ 4*h+2*K+M-10)
    (size : 2*(2*H+K+M) ≤ p+2*C-1) :
    -8*C ≤ 4*h-p ∧ 4*h-p ≤ 2*C-1 ∧
    -(9*C) ≤ (4*h-p)-16 ∧ (4*h-p)-16 ≤ 9*C := by omega

theorem cutoff (C lam m a n : Int) (hC : 16 ≤ C)
    (lo : -8*C ≤ lam) (hi : lam ≤ 2*C-1)
    (hm : m = 4*C+1)
    (ha : a = 2*m + (lam-13)/3) (hn : n = 2*a+1) :
    m ≤ 5*C ∧ 0 ≤ a ∧ a+1 ≤ 9*C ∧ n ≤ 18*C ∧ 2*m ≤ n := by omega

theorem precision (p C h n : Int) (hC : 16 ≤ C) (hp : 300*C < p)
    (lo : -8*C ≤ 4*h-p) (hn : n ≤ 18*C) :
    3*n < h-4 ∧ 12*n+9*C < p ∧ 6*n+4 < p := by omega

theorem rowShift (B n y k t : Int) :
    B - 6*(n-y) - 12*(y-k-t) = B - 6*(n+y) + 12*(k+t) ∧
    B - 6*(n-y) - 6*(y-k-t) = B - 6*n + 6*(k+t) := by
  constructor <;> ring

theorem weight (a : Int) :
    (a+1)*(2*a+1)-3*(a*(a+1)/2) = ((a+1)*(a+2))/2 := by
  have h : a*(a+1)%2 = 0 := by
    rw [Int.mul_emod]
    have he : (a+1)%2 = 0 ∨ a%2 = 0 := by omega
    rcases he with h | h <;> rw [h] <;> simp
  have eq : (a+1)*(a+2) = a*(a+1)+2*(a+1) := by ring
  rw [eq]
  have eq' : (a+1)*(2*a+1) = 2*(a*(a+1))+(a+1) := by ring
  rw [eq']
  omega

#print axioms perturbed
#print axioms nonsingular
end FermatQuarterDet
