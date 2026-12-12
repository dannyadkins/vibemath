import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
noncomputable section
open scoped Topology
open Module
namespace Coleman.Continuity

section
variable {G W P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
    [AddCommGroup W] {n : ℕ} (b : Basis (Fin n) ℤ W) (a : G →* (W ≃ₗ[ℤ] W))

include b in
theorem count_linear : Countable (W ≃ₗ[ℤ] W) := by
  let u := fun x : W ≃ₗ[ℤ] W => fun i => b.equivFun (x (b i))
  apply Function.Injective.countable (f := u)
  intro x y e
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  exact b.equivFun.injective (congrFun e i)

omit [IsTopologicalGroup G] [BaireSpace G] in
theorem fibre_closed (ev : W → P → P) (inj : Function.Injective ev)
    (act : G → P → P) (onto : ∀ g, Function.Surjective (act g))
    (lc : ∀ p, IsLocallyConstant fun g => act g p)
    (equiv : ∀ g w x, ev (a g w) (act g x) = act g (ev w x))
    (v : W ≃ₗ[ℤ] W) : IsClosed {g | a g = v} := by
  have e : {g | a g = v} = ⋂ w, ⋂ x, {g | ev (v w) (act g x) = act g (ev w x)} := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    constructor
    · intro h w x
      rw [← h,equiv]
    · intro h
      apply LinearEquiv.ext
      intro w
      apply inj
      funext p
      obtain ⟨x,rfl⟩ := onto g p
      rw [equiv,h]
  rw [e]
  apply isClosed_iInter
  intro w
  apply isClosed_iInter
  intro x
  simpa only [eq_iff_iff,iff_true] using
    ((lc x).comp₂ (lc (ev w x)) (fun p q => ev (v w) p = q)).isClosed_fiber True

include b in
theorem kernel_open (hc : ∀ v : W ≃ₗ[ℤ] W, IsClosed {g | a g = v}) :
    IsOpen (a.ker : Set G) := by
  have : Countable (W ≃ₗ[ℤ] W) := count_linear b
  obtain ⟨v,g,hg⟩ := nonempty_interior_of_iUnion_of_closed hc (by
    ext h
    exact iff_of_true (Set.mem_iUnion.mpr ⟨a h,rfl⟩) trivial)
  apply a.ker.isOpen_of_one_mem_interior
  rw [mem_interior_iff_mem_nhds]
  have eg : a g = v := interior_subset hg
  have ht := (continuous_const.mul continuous_id : Continuous fun t : G => g*t).continuousAt
    (x := 1)
  have nh : {x | a x = v} ∈ 𝓝 (g*1) := by rw [mul_one]; exact mem_interior_iff_mem_nhds.mp hg
  refine Filter.mem_of_superset (ht.preimage_mem_nhds nh) ?_
  intro x h
  change a (g*x) = v at h
  rw [map_mul,eg] at h
  exact a.mem_ker.mpr (mul_left_cancel (h.trans (mul_one v).symm))

end

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

/-- A finite list of coefficients suffices to determine the conjugate
of a point on an affine chart of finite type. -/
theorem finite_list [Algebra.IsIntegral K Ω] {S : Type} [CommRing S] [Algebra K S]
    (s : Finset S) (hs : Algebra.adjoin K (s : Set S) = ⊤) (u : S →ₐ[K] Ω) :
    IsLocallyConstant (fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp u) := by
  let V := u '' (s : Set S)
  let _ : Finite V := (s.finite_toSet.image u).to_subtype
  let L := IntermediateField.adjoin K V
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  let c := fun τ : Ω ≃ₐ[K] Ω => σ⁻¹ * τ
  have hc : Continuous c := continuous_const.mul continuous_id
  have hn : (L.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) ∈ 𝓝 (c σ) :=
    L.fixingSubgroup_isOpen.mem_nhds (by simp [c])
  filter_upwards [hc.continuousAt.preimage_mem_nhds hn] with τ hτ
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro a ha
  have h := (IntermediateField.mem_fixingSubgroup_iff L (c τ)).mp hτ (u a)
    (IntermediateField.subset_adjoin K V ⟨a,ha,rfl⟩)
  change σ.symm (τ (u a)) = u a at h
  exact (σ.symm_apply_eq.mp h)

#print axioms finite_list

/-- A finite Galois field cut out by the linear action. -/
theorem field_of_action [IsGalois K Ω] {W P : Type} [AddCommGroup W] {n : ℕ}
    (b : Basis (Fin n) ℤ W) (a : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ℤ] W))
    (ev : W → P → P) (inj : Function.Injective ev)
    (act : (Ω ≃ₐ[K] Ω) → P → P) (onto : ∀ g, Function.Surjective (act g))
    (lc : ∀ p, IsLocallyConstant fun g => act g p)
    (equiv : ∀ g w x, ev (a g w) (act g x) = act g (ev w x)) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      L.fixingSubgroup = a.ker ∧ Nonempty ((L ≃ₐ[K] L) ≃* a.range) := by
  have closed := fibre_closed a ev inj act onto lc equiv
  have op := kernel_open b a closed
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨a.ker,closed 1⟩
  let L := IntermediateField.fixedField a.ker
  have he : L.fixingSubgroup = a.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have normal : a.ker.Normal := inferInstance
  obtain ⟨dim,gal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [he]; exact ⟨op,normal⟩)
  have : H.Normal := normal
  exact ⟨L,dim,gal,he,⟨(InfiniteGalois.normalAutEquivQuotient H).symm.trans
    (QuotientGroup.quotientKerEquivRange a)⟩⟩

#print axioms field_of_action

/-- Two embeddings of a normal extension that agree on a subfield
differ by an automorphism fixing that subfield. -/
theorem conjugate_embeddings [Normal K Ω] {F : Type} [Field F]
    (L : IntermediateField K Ω) (u v : Ω →+* F) (h : ∀ a : L, u a = v a) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ ∈ L.fixingSubgroup ∧ ∀ x, u (σ x) = v x := by
  let _ : Algebra Ω F := u.toAlgebra
  let _ : Algebra K F := (u.comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω F := .of_algebraMap_eq' rfl
  let φ : Ω →ₐ[K] F := ⟨v,fun x => (h (algebraMap K L x)).symm⟩
  let σ := φ.restrictNormal' Ω
  have he (x : Ω) : u (σ x) = v x := φ.restrictNormal_commutes Ω x
  refine ⟨σ,(IntermediateField.mem_fixingSubgroup_iff L σ).mpr ?_,he⟩
  intro x hx
  exact u.injective ((he x).trans (h ⟨x,hx⟩).symm)

#print axioms conjugate_embeddings
end Coleman.Continuity
end
