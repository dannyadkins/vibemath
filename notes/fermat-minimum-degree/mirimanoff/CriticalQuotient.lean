import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace FermatCriticalQuotient

open Polynomial

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Arbitrary values can be interpolated over a ring if the node differences are units. -/
theorem interpolate_values (a : ι → R) (ha : ∀ i j, i ≠ j → IsUnit (a i-a j))
    (v : ι → R) : ∃ h : R[X], ∀ i, h.eval (a i) = v i := by
  classical
  let L (i : ι) : R[X] := ∏ j ∈ Finset.univ.erase i, (X-C (a j))
  have diag (i : ι) : IsUnit ((L i).eval (a i)) := by
    simp only [L, eval_prod, eval_sub, eval_X, eval_C]
    exact IsUnit.prod_iff.mpr fun j hj ↦ ha i j (Finset.ne_of_mem_erase hj).symm
  have off (i j : ι) (h : i ≠ j) : (L i).eval (a j) = 0 := by
    simp only [L, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩) (sub_self _)
  refine ⟨∑ i, C (v i * ↑(diag i).unit⁻¹) * L i, fun i ↦ ?_⟩
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single i]
  · have cancel : ↑(diag i).unit⁻¹ * (L i).eval (a i) = 1 :=
      (congrArg ((↑(diag i).unit⁻¹ : R) * ·) (diag i).unit_spec.symm).trans (Units.inv_mul _)
    rw [mul_assoc, cancel, mul_one]
  · intro j _ hj
    simp [off j i hj]
  · simp

/-- Membership in the two-generator ideal can be tested at every node once
the product of the node polynomials belongs to the ideal. -/
theorem mem_pair_iff (a : ι → R) (ha : ∀ i j, i ≠ j → IsUnit (a i-a j))
    (f g h : R[X]) (hcrit : (∏ i, (X-C (a i))) ∈ Ideal.span ({f,g} : Set R[X])) :
    h ∈ Ideal.span ({f,g} : Set R[X]) ↔
      ∀ i, h.eval (a i) ∈ Ideal.span ({f.eval (a i),g.eval (a i)} : Set R) := by
  classical
  constructor
  · rintro hmem i
    obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hmem
    exact Ideal.mem_span_pair.mpr ⟨u.eval (a i), v.eval (a i), by simp⟩
  · intro hmem
    choose u v huv using fun i ↦ Ideal.mem_span_pair.mp (hmem i)
    obtain ⟨U,hU⟩ := interpolate_values a ha u
    obtain ⟨V,hV⟩ := interpolate_values a ha v
    have div : (∏ i, (X-C (a i))) ∣ h-(U*f+V*g) := by
      apply Fintype.prod_dvd_of_coprime (fun i j hij ↦ isCoprime_X_sub_C_of_isUnit_sub (ha i j hij))
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      simp [hU, hV, huv i]
    obtain ⟨k,hk⟩ := div
    have hmul := (Ideal.span ({f,g} : Set R[X])).mul_mem_right k hcrit
    have hadd : U*f+V*g ∈ Ideal.span ({f,g} : Set R[X]) := Ideal.mem_span_pair.mpr ⟨U,V,rfl⟩
    exact sub_add_cancel h (U*f+V*g) ▸ (Ideal.span ({f,g} : Set R[X])).add_mem (hk ▸ hmul) hadd

/-- The whole intersection algebra splits into the scalar evaluation quotients.
This retains every primary exponent, including higher-depth common evaluations. -/
noncomputable def intersectionEquiv (a : ι → R) (ha : ∀ i j, i ≠ j → IsUnit (a i-a j))
    (f g : R[X]) (hcrit : (∏ i, (X-C (a i))) ∈ Ideal.span ({f,g} : Set R[X])) :
    R[X] ⧸ Ideal.span ({f,g} : Set R[X]) ≃+*
      ∀ i, R ⧸ Ideal.span ({f.eval (a i),g.eval (a i)} : Set R) := by
  classical
  let J (i : ι) := Ideal.span ({f.eval (a i),g.eval (a i)} : Set R)
  let e : R[X] →+* (∀ i, R ⧸ J i) :=
    RingHom.pi fun i ↦ (Ideal.Quotient.mk (J i)).comp (evalRingHom (a i))
  have hker : Ideal.span ({f,g} : Set R[X]) = RingHom.ker e := by
    ext h
    rw [mem_pair_iff a ha f g h hcrit, RingHom.mem_ker]
    exact ⟨fun H ↦ funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (H i),
      fun H i ↦ Ideal.Quotient.eq_zero_iff_mem.mp (congrFun H i)⟩
  have hsurj : Function.Surjective e := by
    intro b
    choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (b i)
    obtain ⟨h,hh⟩ := interpolate_values a ha v
    exact ⟨h, funext fun i ↦ (congrArg (Ideal.Quotient.mk (J i)) (hh i)).trans (hv i)⟩
  exact (Ideal.quotEquivOfEq hker).trans (e.quotientKerEquivOfSurjective hsurj)

theorem derivative_mem_cut (f g : R[X]) :
    (f*g).derivative ∈ Ideal.span ({f,g} : Set R[X]) := by
  rw [derivative_mul]
  exact Ideal.mem_span_pair.mpr ⟨g.derivative,f.derivative,by ring⟩

theorem derivative_mem_factor (f g : R[X]) :
    (f*g).derivative ∈ Ideal.span ({f,f.derivative} : Set R[X]) := by
  rw [derivative_mul]
  exact Ideal.mem_span_pair.mpr ⟨g.derivative,g,by ring⟩

/-- A fixed integer matrix dividing a polynomial matrix on the left
divides every coefficient of its determinant by its determinant. -/
theorem det_dvd_coeff {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ R)
    (M V : Matrix κ κ R[X]) (h : M = B.map C * V) (j : ℕ) :
    B.det ∣ M.det.coeff j := by
  have hd : (B.map (C : R →+* R[X])).det = C B.det := (RingHom.map_det C B).symm
  rw [h, Matrix.det_mul, hd, coeff_C_mul]
  exact dvd_mul_right _ _

/-- The two complementary height budgets force at least half the total
cyclotomic degree to support common primes, up to the displayed errors. -/
theorem coverage {p d A m F L E error cost : ℝ}
    (hp : 0 < p) (hm : 0 < m) (hd : 2*d ≤ p) (hF : m ≤ F)
    (hbudget : 2*m ≤ p*A)
    (lower : (p-2*d)*F+d^2*A-error*m ≤ cost)
    (upper : cost ≤ (L+E)*m) :
    p-2*d+2*d^2/p ≤ L+E+error ∧ p/2 ≤ L+E+error := by
  have ha : d^2*A ≤ (L+E+error-(p-2*d))*m := by
    nlinarith only [lower, upper, mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hd)]
  have hb : (2*d^2)*m ≤ (p*(L+E+error-(p-2*d)))*m := by
    nlinarith only [mul_le_mul_of_nonneg_left hbudget (sq_nonneg d),
      mul_le_mul_of_nonneg_left ha hp.le]
  have hc := le_of_mul_le_mul_right hb hm
  constructor
  · have hdiv : 2*d^2/p ≤ L+E+error-(p-2*d) := (div_le_iff₀ hp).mpr (by linarith only [hc])
    linarith
  · apply le_of_mul_le_mul_left (a := p) _ hp
    nlinarith only [hc, sq_nonneg (p-2*d)]

/-- If capped local contributions supply half the total degree, many orders
must supply at least a quarter of their own degree. -/
theorem heavy_orders {κ : Type*} (s : Finset κ) (weight localCost : κ → ℝ)
    (p error : ℝ) (total : ∑ i ∈ s, weight i ≤ p)
    (needed : p/2-error ≤ ∑ i ∈ s, min (weight i) (localCost i)) :
    (p-4*error)/3 ≤ ∑ i ∈ s, if weight i ≤ 4*localCost i then weight i else 0 := by
  classical
  have bound : 4 * (∑ i ∈ s, min (weight i) (localCost i)) ≤
      (∑ i ∈ s, weight i) + 3 * (∑ i ∈ s, if weight i ≤ 4*localCost i then weight i else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : weight i ≤ 4*localCost i
    · simp only [hi, ↓reduceIte]
      linarith only [min_le_left (weight i) (localCost i)]
    · simp only [hi, ↓reduceIte]
      linarith only [min_le_right (weight i) (localCost i), lt_of_not_ge hi]
  linarith only [bound, total, needed]

#print axioms heavy_orders
#print axioms det_dvd_coeff
#print axioms coverage
#print axioms intersectionEquiv
#print axioms derivative_mem_cut
#print axioms derivative_mem_factor
end FermatCriticalQuotient
