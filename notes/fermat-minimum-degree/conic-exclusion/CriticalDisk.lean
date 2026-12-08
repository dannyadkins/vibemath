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
end FermatDiscriminant
