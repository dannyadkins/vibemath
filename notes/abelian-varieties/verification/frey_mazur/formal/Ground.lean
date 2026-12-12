import frey_mazur.formal.Reading

set_option autoImplicit false
noncomputable section
namespace Coleman.Ground
open CategoryTheory AlgebraicGeometry AV AV.ExtensionPoints AV.Change Filter Topology Set
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K}
local notation "Ω" => AlgebraicClosure K

def point (y : Values A ℂ) : Strong.Points ℂ A.G.X.left :=
  Points.forget A ℂ y ≫ projection Ω A

def pos (y : Values A ℂ) := Reading.loc (point y)

theorem continuous : Continuous (pos (A := A)) :=
  Reading.open_loc.comp ((Strong.morphism (F := ℂ) (projection Ω A)).comp Points.faithful.continuous)

def Regular (U : Set A.G.X.left) (f : Values A ℂ → ℂ) :=
  ∀ y, pos y ∈ U → ∃ (R : CommRingCat.{0}) (v : Spec R ⟶ A.G.X.left) (_ : IsOpenImmersion v)
    (r : R), pos y ∈ range v ∧ ∀ z w, w ≫ v = point z → f z = Strong.value ℂ r w

theorem geo (x : A.Points) :
    point (includePt ℂ A x) = j Ω ℂ ≫ (Additive.toMul x).left := by
  change (j Ω ℂ ≫ (up Ω x).left) ≫ projection Ω A = _
  rw [Category.assoc,up_fst]

theorem loc_pre {F L : Type} [Field F] [Field L] {X : Scheme.{0}}
    (e : Spec (.of F) ⟶ Spec (.of L)) (x : Spec (.of L) ⟶ X) :
    Reading.loc (e ≫ x) = Reading.loc x :=
  congrArg x.base (Subsingleton.elim (e (IsLocalRing.closedPoint F)) (IsLocalRing.closedPoint L))

theorem fixed (x : A.Points) (σ : Gal K) :
    pos (includePt ℂ A (action A σ x)) = pos (includePt ℂ A x) := by
  simp only [pos,geo,loc_pre]
  exact loc_pre (sourceMap σ).left (Additive.toMul x).left

theorem value {R : CommRingCat.{0}} (r : R) (w : Spec (.of Ω) ⟶ Spec R) :
    Strong.value ℂ r (j Ω ℂ ≫ w) = algebraMap Ω ℂ ((Spec.preimage w).hom r) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective w
  rw [Strong.value,j,← Spec.map_comp,Spec.preimage_map,Spec.preimage_map]
  rfl

theorem equiv {U : Set A.G.X.left} {f : Values A ℂ → ℂ} (h : Regular U f)
    (x : A.Points) (hx : pos (includePt ℂ A x) ∈ U) :
    ∃ t : Ω, f (includePt ℂ A x) = algebraMap Ω ℂ t ∧ ∀ σ : Gal K,
      f (includePt ℂ A (action A σ x)) = algebraMap Ω ℂ (σ t) := by
  obtain ⟨R,v,hv,r,hy,k⟩ := h _ hx
  rw [pos,geo,loc_pre] at hy
  obtain ⟨w,hw⟩ := (Reading.enter v _).mp hy
  obtain ⟨φ,rfl⟩ := Spec.map_surjective w
  refine ⟨φ.hom r,?_,?_⟩
  · rw [k _ (j Ω ℂ ≫ Spec.map φ) (by rw [Category.assoc,hw,geo]),value,Spec.preimage_map]
  intro σ
  rw [k _ (j Ω ℂ ≫ (sourceMap σ).left ≫ Spec.map φ) (by rw [Category.assoc,Category.assoc,hw,geo];rfl),
    value]
  change algebraMap Ω ℂ ((Spec.preimage (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
    Spec.map φ)).hom r) = _
  rw [← Spec.map_comp,Spec.preimage_map]
  rfl

#print axioms fixed
#print axioms equiv
theorem differentiable [CharZero K] {U : Set A.G.X.left} {f : Values A ℂ → ℂ}
    (h : Regular U f) (x : Holomorphic.V A) (hx : pos (Universal.cover A x) ∈ U) :
    DifferentiableAt ℂ (f ∘ Universal.cover A) x := by
  obtain ⟨R,v,hv,r,hy,k⟩ := h _ hx
  let P := projection Ω A
  let W : A.geometric.G.X.left.Opens :=
    ⟨P ⁻¹' range v,(IsOpenImmersion.isOpen_range v).preimage P.continuous⟩
  obtain ⟨S,u,hu,hm,hs⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show Reading.loc (Points.forget A ℂ (Universal.cover A x)) ∈ W from hy)
  have sub : range (u ≫ P) ⊆ range v := by
    rintro _ ⟨t,rfl⟩
    exact hs ⟨t,rfl⟩
  obtain ⟨s,he⟩ : ∃ s : Spec S ⟶ Spec R, s ≫ v = u ≫ P :=
    ⟨_,IsOpenImmersion.lift_fac _ _ sub⟩
  obtain ⟨φ,rfl⟩ := Spec.map_surjective s
  obtain ⟨w,hw⟩ := (Reading.enter u _).mp hm
  apply Universal.coordinate u (φ.hom r) f _ x w hw
  intro y a ha
  rw [k y (a ≫ Spec.map φ) (by rw [Category.assoc,he]; exact (Category.assoc a u P).symm.trans (congrArg (fun e => e ≫ P) ha))]
  obtain ⟨ψ,rfl⟩ := Spec.map_surjective a
  rw [Strong.value,Strong.value,← Spec.map_comp,Spec.preimage_map,Spec.preimage_map]
  rfl

#print axioms differentiable
end Coleman.Ground
end
