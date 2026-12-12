import frey_mazur.formal.Phase
import Mathlib.Analysis.Complex.Liouville


set_option autoImplicit false
noncomputable section
namespace Coleman.Weight
open Phase Set
open scoped ComplexConjugate Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (H : Kernel E)
    {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] (p : E →+ Y) (r : E → ℂ)

def power (z : E) := π * (H.B z z).re / 2

theorem expand (x y : E) :
    power H (x + y) = power H x + power H y + π * (H.B x y).re := by
  unfold power
  rw [H.add,H.add_right,H.add_right,H.symm y x]
  simp only [Complex.add_re,Complex.conj_re]
  ring

theorem onLine (x : E) (c : ℂ) : power H (c • x) = ‖c‖ ^ 2 * power H x := by
  unfold power
  rw [H.mul,H.mul_right,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

def gauge (θ : E → ℂ) (z : E) := ‖θ z‖ / Real.exp (power H z)

theorem shift {θ : E → ℂ} {x : E} (nr : ∀ z, r z ≠ 0)
    (hx : H.Twist r x) (hs : r (-x) = r x)
    (ht : ∀ z, θ (z+x) = θ z * (r x / r 0) * Complex.exp (π * H.B z x)) (z : E) :
    gauge H θ (z + x) = gauge H θ z := by
  rw [gauge,gauge,ht,norm_mul,norm_mul,H.norm_factor r nr hx hs,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,expand,
    Real.exp_add,Real.exp_add]
  unfold power
  field_simp

theorem bound [CompactSpace Y] (hp : IsOpenQuotientMap p)
    (hc : Continuous (fun z => (H.B z z).re)) (θ : E → ℂ) (hd : Differentiable ℂ θ)
    (hg : ∀ x, p x = 0 → ∀ z, gauge H θ (z+x) = gauge H θ z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖θ z‖ ≤ M * Real.exp (power H z) := by
  have ct : Continuous (gauge H θ) := by
    apply hd.continuous.norm.div _ (fun x => Real.exp_ne_zero _)
    exact (continuous_const.mul hc |>.div_const 2).rexp
  have f : Function.FactorsThrough (gauge H θ) (⇑p) := by
    intro x y e
    simpa only [show y + (x-y) = x by abel] using hg (x-y) (by rw [map_sub,e,sub_self]) y
  obtain ⟨g,eg⟩ := (Function.factorsThrough_iff _).mp f
  have cg : Continuous g := hp.isQuotientMap.continuous_iff.mpr (eg ▸ ct)
  obtain ⟨C,hC⟩ := (isCompact_range cg).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro z
  apply (div_le_iff₀ (Real.exp_pos _)).mp
  change gauge H θ z ≤ _
  rw [eg]
  exact (hC (mem_range_self _)).trans (le_max_right _ _)

theorem positive [CompactSpace Y] (hp : IsOpenQuotientMap p)
    (hc : Continuous (fun z => (H.B z z).re)) (θ : E → ℂ) (hd : Differentiable ℂ θ)
    (hg : ∀ x, p x = 0 → ∀ z, gauge H θ (z+x) = gauge H θ z)
    (x : E) (t : ℂ) (ne : θ (t • x) ≠ θ 0) : 0 < (H.B x x).re := by
  by_contra! bad
  obtain ⟨M,hm,h⟩ := bound H p hp hc θ hd hg
  let f := fun z : ℂ => θ (z • x)
  have d : Differentiable ℂ f := hd.comp (differentiable_id.smul_const _)
  have b : Bornology.IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M,?_⟩
    rintro _ ⟨z,rfl⟩
    apply (h (z • x)).trans
    refine (mul_le_mul_of_nonneg_left ?_ hm).trans (mul_one M).le
    rw [Real.exp_le_one_iff,onLine]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le bad) (by norm_num))
  exact ne (by simpa [f] using d.apply_eq_apply_of_bounded b t 0)

#print axioms shift
#print axioms bound
#print axioms positive
end Coleman.Weight
end
