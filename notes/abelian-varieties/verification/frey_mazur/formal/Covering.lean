import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Covering
open Module Topology
variable {n : ℕ} {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
local notation "E" => Fin n → ℝ

theorem lift_linear (p : (E) →+ Y) (h : IsCoveringMap p) (f : Y →+ Y) (hf : Continuous f) :
    ∃ F : Module.End ℝ (E), ∀ x, p (F x) = f (p x) := by
  let m : C((E), Y) := ⟨f ∘ p, hf.comp h.continuous⟩
  obtain ⟨F,⟨hz,he⟩,_⟩ := h.existsUnique_continuousMap_lifts m 0 0
    (by change p 0 = f (p 0);simp)
  have e (x : E) : p (F x) = f (p x) := congrFun he x
  have hadd (x y : E) : F (x+y) = F x + F y := by
    have same : (fun z => F (x+z)) = (fun z => F x + F z) := by
      apply h.eq_of_comp_eq (F.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.add F.continuous) _ 0 (by simp [hz])
      funext z
      simp [e]
    exact congrFun same y
  let a : (E) →+ (E) := ⟨⟨F,hz⟩,hadd⟩
  exact ⟨(a.toRealLinearMap F.continuous).toLinearMap,e⟩

#print axioms lift_linear

theorem full [CompactSpace Y] (p : (E) →+ Y) (h : IsCoveringMap p)
    (sur : Function.Surjective p) [DiscreteTopology (AddSubgroup.toIntSubmodule p.ker)] :
    IsZLattice ℝ (AddSubgroup.toIntSubmodule p.ker) := by
  let L := AddSubgroup.toIntSubmodule p.ker
  constructor
  refine top_unique fun x _ => ?_
  by_contra hx
  obtain ⟨f,hf,hL⟩ := Submodule.exists_le_ker_of_notMem hx
  let v : Y → ℝ := f ∘ Function.surjInv sur
  have e : v ∘ p = f := by
    funext z
    apply sub_eq_zero.mp
    change f (Function.surjInv sur (p z)) - f z = 0
    rw [← map_sub]
    apply hL
    apply Submodule.subset_span
    change p (_ - _) = 0
    rw [map_sub,Function.surjInv_eq sur,sub_self]
  have hv : Continuous v := (h.isQuotientMap sur).continuous_iff.mpr
    (e.symm ▸ f.continuous_of_finiteDimensional)
  have onto : Function.Surjective f := LinearMap.surjective_iff_ne_zero.mpr
    (fun e => hf (by rw [e];rfl))
  obtain ⟨a,ha⟩ := (isCompact_range hv).bddAbove
  obtain ⟨z,hz⟩ := onto (a+1)
  exact (lt_add_one a).not_ge (ha (show a+1 ∈ Set.range v from
    ⟨p z, (congrFun e z).trans hz⟩))

theorem normalized [CompactSpace Y] (p : (E) →+ Y) (h : IsCoveringMap p)
    (sur : Function.Surjective p) :
    ∃ q : (E) →+ Y, IsCoveringMap q ∧ Function.Surjective q ∧
      ∀ x, q x = 0 ↔ ∃ z : Fin n → ℤ, (fun i => (z i : ℝ)) = x := by
  let L := AddSubgroup.toIntSubmodule p.ker
  have : DiscreteTopology L := (h 0).discreteTopology_fiber
  have : IsZLattice ℝ L := full p h sur
  let b := IsZLattice.basis L
  let B := b.ofZLatticeBasis ℝ L
  let c := B.equivFun
  let q := p.comp c.symm.toLinearMap.toAddMonoidHom
  refine ⟨q,h.comp_homeomorph c.symm.toContinuousLinearEquiv.toHomeomorph,
    sur.comp c.symm.surjective,?_⟩
  have key (z : L) : c z = fun i => (b.equivFun z i : ℝ) := by
    funext i
    exact b.ofZLatticeBasis_repr_apply ℝ L z i
  intro x
  change c.symm x ∈ L ↔ _
  constructor
  · intro hmem
    exact ⟨b.equivFun ⟨_,hmem⟩,(key ⟨_,hmem⟩).symm.trans (c.apply_symm_apply _)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨v,rfl⟩ := b.equivFun.surjective z
    rw [← key,c.symm_apply_apply]
    exact v.property

#print axioms full
#print axioms normalized

theorem linear_action {R : Type} [Ring R] (p : (E) →+ Y) (h : IsCoveringMap p)
    (ρ : R →+* AddMonoid.End Y) (cont : ∀ u, Continuous (ρ u)) :
    ∃ F : R →+* Module.End ℝ (E), ∀ u x, p (F u x) = ρ u (p x) := by
  choose f hf using fun u => lift_linear p h (ρ u) (cont u)
  have uniq (a b : Module.End ℝ (E)) (e : ∀ x, p (a x) = p (b x)) : a = b :=
    LinearMap.ext (congrFun (h.eq_of_comp_eq a.continuous_of_finiteDimensional
      b.continuous_of_finiteDimensional (funext e) 0 (by simp)))
  refine ⟨{ toFun := f
            map_zero' := uniq _ _ (by intro x; simp [hf]; rfl)
            map_one' := uniq _ _ (by intro x; simp [hf]; rfl)
            map_add' := fun a b => uniq _ _ (by intro x; simp [hf]; rfl)
            map_mul' := fun a b => uniq _ _ (by intro x; simp [hf]; rfl) },hf⟩

#print axioms linear_action
end Coleman.Covering
end
