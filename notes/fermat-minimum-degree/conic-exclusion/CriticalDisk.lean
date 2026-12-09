import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

namespace FermatDiscriminant

open scoped PowerSeries Polynomial
open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]

/-- A first-order prime divisor of a critical value makes its prepared
local polynomial Eisenstein. The reduction order gives its exact degree. -/
theorem prepared_isEisenstein (g : A⟦X⟧) (hg : g.map (residue A) ≠ 0)
    (hsimple : g.constantCoeff ∉ maximalIdeal A ^ 2) :
    (g.weierstrassDistinguished hg).IsEisensteinAt (maximalIdeal A) := by
  let f := g.weierstrassDistinguished hg
  have dist := g.isDistinguishedAt_weierstrassDistinguished hg
  refine ⟨?_, dist.mem, ?_⟩
  · rw [dist.monic.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsMaximal.ne_top inferInstance)
  · intro h0
    apply hsimple
    have hconst := congrArg (constantCoeff (R := A))
      (g.eq_weierstrassDistinguished_mul_weierstrassUnit hg)
    rw [map_mul, Polynomial.constantCoeff_coe] at hconst
    rw [hconst]
    exact Ideal.mul_mem_right _ _ h0

theorem prepared_degree_and_irreducible [IsDomain A] (g : A⟦X⟧) (hg : g.map (residue A) ≠ 0)
    {r : ℕ} (hr : (g.map (residue A)).order.toNat = r) (hpos : 0 < r)
    (hsimple : g.constantCoeff ∉ maximalIdeal A ^ 2) :
    (g.weierstrassDistinguished hg).natDegree = r ∧
      Irreducible (g.weierstrassDistinguished hg) := by
  have deg := (g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit
    hg).natDegree_eq_toNat_order_map.trans hr
  exact ⟨deg, (prepared_isEisenstein g hg hsimple).irreducible inferInstance
    (g.isDistinguishedAt_weierstrassDistinguished hg).monic.isPrimitive (deg ▸ hpos)⟩

#print axioms prepared_degree_and_irreducible

/-- If the constant term has valuation one modulo the contact order, rescale
the local parameter before applying preparation. For quadratic contact this
covers every positive odd valuation. -/
theorem eisenstein_after_rescaling [IsDomain A] (t c : A) (u : A⟦X⟧)
    (hu : IsUnit u) {r : ℕ} (hr : 0 < r) (hc : c ∈ maximalIdeal A)
    (hc2 : c ∉ maximalIdeal A ^ 2) :
    ∃ (f : Polynomial A) (v : A⟦X⟧), f.natDegree = r ∧
      f.IsEisensteinAt (maximalIdeal A) ∧ Irreducible f ∧ IsUnit v ∧
      rescale t (C (t^r * c) + X^r * u) = C (t^r) * ((f : A⟦X⟧) * v) := by
  let g : A⟦X⟧ := C c + X^r * rescale t u
  have hv := (hu.map (rescale t)).map (PowerSeries.map (residue A))
  have hred : g.map (residue A) =
      X^r * (rescale t u).map (residue A) := by
    simp [g, (residue_eq_zero_iff c).mpr hc]
  have hn : g.map (residue A) ≠ 0 := by
    rw [hred]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hv.ne_zero
  have horder : (g.map (residue A)).order.toNat = r := by
    rw [hred, order_mul, order_X_pow, order_zero_of_isUnit hv, add_zero]
    rfl
  have hconst : g.constantCoeff ∉ maximalIdeal A ^ 2 := by
    simpa [g, Nat.ne_of_gt hr] using hc2
  obtain ⟨hd, hi⟩ := prepared_degree_and_irreducible g hn horder hr hconst
  refine ⟨_, _, hd, prepared_isEisenstein g hn hconst, hi, g.isUnit_weierstrassUnit hn, ?_⟩
  rw [← g.eq_weierstrassDistinguished_mul_weierstrassUnit hn]
  have hC (a : A) : rescale t (C a) = C a := by
    apply PowerSeries.ext
    intro n
    rw [coeff_rescale, coeff_C]
    by_cases h : n = 0 <;> simp [h]
  simp only [map_add, hC, map_mul, map_pow, rescale_X, mul_pow, g, mul_add, mul_assoc]

#print axioms eisenstein_after_rescaling
end FermatDiscriminant
