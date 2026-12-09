import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GroupWithZero.Associated

namespace FermatCriticalFactors

open Polynomial

/-- At a critical value divisible exactly once by a prime, a vanishing
factor has a nonvanishing cofactor and is itself critical modulo the prime. -/
theorem critical_in_factor {R : Type*} [CommRing R] {π x : R} (hπ : Prime π)
    (f g : R[X]) (hf : π ∣ f.eval x)
    (hs : ¬ π ^ 2 ∣ (f * g).eval x)
    (hc : π ∣ (f * g).derivative.eval x) :
    (¬ π ∣ g.eval x) ∧ π ∣ f.derivative.eval x := by
  have hg : ¬ π ∣ g.eval x := by
    intro h
    apply hs
    simpa [eval_mul, pow_two] using mul_dvd_mul hf h
  refine ⟨hg, ?_⟩
  rw [derivative_mul, eval_add, eval_mul, eval_mul] at hc
  exact (hπ.dvd_or_dvd ((dvd_add_left (hf.mul_right _)).mp hc)).resolve_right hg

/-- Each evaluation row can have a different divisor, including a different power
of the same uniformizer. -/
theorem weights_dvd_det_of_rows {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (w : ι → R) (M B : Matrix ι ι R) (hB : IsUnit B.det)
    (h : ∀ i j, w i ∣ (B * M) i j) : (∏ i, w i) ∣ M.det := by
  choose A hA using h
  have he : B * M = Matrix.of (fun i j => w i * (Matrix.of A) i j) := by
    ext i j
    exact hA i j
  have hdvd : (∏ i, w i) ∣ (B * M).det := by
    rw [he, Matrix.det_mul_column w (Matrix.of A)]
    exact dvd_mul_right _ _
  rwa [Matrix.det_mul, hB.dvd_mul_left] at hdvd

theorem pow_dvd_det_of_rows {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (π : R) (M B : Matrix ι ι R) (hB : IsUnit B.det) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j, π ∣ (B * M) i j) :
    π ^ s.card ∣ M.det := by
  classical
  let w i := if i ∈ s then π else 1
  have hd (i j : ι) : w i ∣ (B*M) i j := by
    by_cases hi : i ∈ s
    · simpa [w, hi] using h i hi j
    · simp [w, hi]
  simpa [w] using weights_dvd_det_of_rows w M B hB hd

/-- The full sum of contact depths at distinct residue nodes counts in the resultant. -/
theorem weighted_nodes_dvd_resultant {R : Type*} [CommRing R] {m n : ℕ}
    (w : Fin (m + n) → R) (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (v : Fin (m + n) → R) (hv : ∀ i j, i < j → IsUnit (v j - v i))
    (h : ∀ i, w i ∣ f.eval (v i) ∧ w i ∣ g.eval (v i)) :
    (∏ i, w i) ∣ f.resultant g m n := by
  classical
  have hu : IsUnit (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    exact IsUnit.prod_univ_iff.mpr fun i =>
      IsUnit.prod_iff.mpr fun j hj => hv i j (Finset.mem_Ioi.mp hj)
  apply weights_dvd_det_of_rows w (f.sylvester g m n) (Matrix.vandermonde v) hu
  intro i j
  let b := ((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv
  let u := sylvesterMap f g hf hg (b j)
  have hdeg : (u : R[X]).natDegree < m + n := by
    by_cases hz : (u : R[X]) = 0
    · simpa [hz] using (Nat.zero_lt_of_lt j.isLt)
    exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp u.property)
  have ev : (Matrix.vandermonde v * f.sylvester g m n) i j = (u : R[X]).eval (v i) := by
    rw [Matrix.mul_apply, ← toMatrix_sylvesterMap' f g hf hg,
      eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.vandermonde_apply, LinearMap.toMatrix_apply, degreeLT.basis_repr]
    exact mul_comm _ _
  rw [ev]
  change w i ∣ (f * ((b j).2 : R[X]) + g * ((b j).1 : R[X])).eval (v i)
  simpa only [eval_add, eval_mul] using
    dvd_add ((h i).1.mul_right _) ((h i).2.mul_right _)

theorem common_nodes_dvd_resultant {R : Type*} [CommRing R] {m n : ℕ}
    (π : R) (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (v : Fin (m + n) → R) (hv : ∀ i j, i < j → IsUnit (v j - v i))
    (s : Finset (Fin (m + n)))
    (h : ∀ i ∈ s, π ∣ f.eval (v i) ∧ π ∣ g.eval (v i)) :
    π ^ s.card ∣ f.resultant g m n := by
  classical
  let w i := if i ∈ s then π else 1
  have hw i : w i ∣ f.eval (v i) ∧ w i ∣ g.eval (v i) := by
    by_cases hi : i ∈ s
    · simpa [w, hi] using h i hi
    · simp [w, hi]
  simpa [w] using weighted_nodes_dvd_resultant w f g hf hg v hv hw

/-- For a monic polynomial, distinct nodes at which both the polynomial
and its derivative vanish modulo π give divisibility of its discriminant. -/
theorem common_nodes_dvd_discr {R : Type*} [CommRing R]
    (π : R) (f : R[X]) (hf : f.Monic) (hd : 0 < f.degree)
    (v : Fin (f.natDegree + (f.natDegree - 1)) → R)
    (hv : ∀ i j, i < j → IsUnit (v j - v i)) (s : Finset _)
    (h : ∀ i ∈ s, π ∣ f.eval (v i) ∧ π ∣ f.derivative.eval (v i)) :
    π ^ s.card ∣ f.discr := by
  have hr := common_nodes_dvd_resultant π f f.derivative le_rfl
    (natDegree_derivative_le f) v hv s h
  rwa [resultant_deriv hd, hf.leadingCoeff, mul_one, (isUnit_neg_one.pow _).dvd_mul_left] at hr



/-- Each selected node supplies an evaluation row. Coefficient rows complete the
square matrix without any lower bound on the size of the residue field. -/
private theorem partial_sylvester {R : Type*} [CommRing R] {m n r : ℕ}
    (hr : r ≤ m+n) (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (v : Fin r → R) :
    ∃ B S : Matrix (Fin r ⊕ Fin (m+n-r)) (Fin r ⊕ Fin (m+n-r)) R,
      S.det = f.resultant g m n ∧ B.det = (Matrix.vandermonde v).det ∧
      ∀ i j, ∃ a b : R, (B*S) (.inl i) j = f.eval (v i)*a + g.eval (v i)*b := by
  classical
  let s := m+n-r
  let e : Fin r ⊕ Fin s ≃ Fin (m+n) := finSumFinEquiv.trans (finCongr (by dsimp [s]; omega))
  let H : Matrix (Fin r) (Fin s) R := Matrix.of fun i j => (v i)^(r+j.val)
  let B := Matrix.fromBlocks (Matrix.vandermonde v) H 0 (1 : Matrix (Fin s) (Fin s) R)
  let S := f.sylvester g m n
  let S' := S.submatrix e e
  refine ⟨B, S', Matrix.det_submatrix_equiv_self e S, by simp [B], ?_⟩
  intro i j
  have row (k : Fin r ⊕ Fin s) : B (.inl i) k = (v i)^(e k).val := by
    cases k <;> rfl
  have ev : (B*S') (.inl i) j = ∑ k : Fin (m+n), (v i)^k.val * S k (e j) := by
    rw [Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * S (e k) (e j)) (row k)
  let b := ((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv
  let u := sylvesterMap f g hf hg (b (e j))
  have hdeg : (u : R[X]).natDegree < m+n := by
    by_cases hz : (u : R[X]) = 0
    · simpa [hz] using (Nat.zero_lt_of_lt (e j).isLt)
    exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp u.property)
  have eval : (B*S') (.inl i) j = (u : R[X]).eval (v i) := by
    rw [ev, eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    dsimp only [S]
    rw [← toMatrix_sylvesterMap' f g hf hg]
    apply Finset.sum_congr rfl
    intro k _
    simp only [LinearMap.toMatrix_apply, degreeLT.basis_repr]
    exact mul_comm _ _
  refine ⟨((b (e j)).2 : R[X]).eval (v i), ((b (e j)).1 : R[X]).eval (v i), ?_⟩
  rw [eval]
  change (f * ((b (e j)).2 : R[X]) + g * ((b (e j)).1 : R[X])).eval (v i) = _
  simp only [eval_add, eval_mul]

/-- Distinct common residue roots give ideal-power divisibility directly in the
original ring, even when the maximal ideal has no global generator. -/
theorem resultant_mem_pow_of_nodes {R : Type*} [CommRing R] {m n r : ℕ}
    (P : Ideal R) [P.IsMaximal] (hr : r ≤ m+n) (f g : R[X]) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (v : Fin r → R)
    (hv : ∀ i j, i < j → v j-v i ∉ P)
    (h : ∀ i, f.eval (v i) ∈ P ∧ g.eval (v i) ∈ P) :
    f.resultant g m n ∈ P^r := by
  classical
  obtain ⟨B,S,hS,hB,he⟩ := partial_sylvester hr f g hf hg v
  have nonzero : B.det ∉ P := by
    rw [hB, Matrix.det_vandermonde]
    intro hm
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    obtain ⟨j, hj, hij⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hv i j (Finset.mem_Ioi.mp hj) hij
  have left (i : Fin r) (j) : (B*S) (.inl i) j ∈ P := by
    obtain ⟨a,b,hab⟩ := he i j
    rw [hab]
    exact P.add_mem (P.mul_mem_right _ (h i).1) (P.mul_mem_right _ (h i).2)
  have mem : (B*S).det ∈ P^r := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Ideal.sum_mem
    intro σ _
    apply Ideal.mul_mem_left
    simp only [Matrix.transpose_apply, Fintype.prod_sum_type]
    apply Ideal.mul_mem_right
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ : Fin r => P)
        (fun i _ => left i (σ (.inl i))))
  rw [Matrix.det_mul, hS] at mem
  exact (Ideal.IsMaximal.mul_mem_pow P mem).resolve_left nonzero

theorem discr_mem_pow_of_nodes {R : Type*} [CommRing R] {r : ℕ} (P : Ideal R) [P.IsMaximal]
    (f : R[X]) (hf : f.Monic) (hd : 0 < f.degree) (hr : r ≤ f.natDegree + (f.natDegree-1))
    (v : Fin r → R) (hv : ∀ i j, i < j → v j-v i ∉ P)
    (h : ∀ i, f.eval (v i) ∈ P ∧ f.derivative.eval (v i) ∈ P) : f.discr ∈ P^r := by
  have hz := resultant_mem_pow_of_nodes P hr f f.derivative le_rfl (natDegree_derivative_le f) v hv h
  rw [resultant_deriv hd, hf.leadingCoeff, mul_one] at hz
  exact ((P^r).unit_mul_mem_iff_mem (isUnit_neg_one.pow _)).mp hz

#print axioms resultant_mem_pow_of_nodes
#print axioms discr_mem_pow_of_nodes
#print axioms weighted_nodes_dvd_resultant
#print axioms common_nodes_dvd_discr
#print axioms common_nodes_dvd_resultant
#print axioms critical_in_factor
#print axioms pow_dvd_det_of_rows

end FermatCriticalFactors
