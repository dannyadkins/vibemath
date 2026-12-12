import frey_mazur.formal.GraphMap

set_option autoImplicit false
noncomputable section
namespace Coleman.Reading
open AlgebraicGeometry CategoryTheory AV.ExtensionPoints Filter Topology Set
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Classical
attribute [local instance] Strong.space Points.top
variable {F : Type} [Field F] {R S : CommRingCat.{0}} {X : Scheme.{0}}

def loc (z : Spec (.of F) ⟶ X) : X := z (IsLocalRing.closedPoint F)

theorem enter (v : Spec R ⟶ X) [IsOpenImmersion v] (z : Spec (.of F) ⟶ X) :
    loc z ∈ range v ↔ ∃ w, w ≫ v = z := by
  constructor
  · intro h
    have w : range z ⊆ range v := by
      rintro _ ⟨t,rfl⟩
      rw [Subsingleton.elim t (IsLocalRing.closedPoint F)]
      exact h
    exact ⟨_,IsOpenImmersion.lift_fac _ _ w⟩
  · rintro ⟨w,rfl⟩
    exact ⟨loc w,rfl⟩

theorem basic (z : Spec (.of F) ⟶ Spec R) (r : R) :
    loc z ∈ PrimeSpectrum.basicOpen r ↔ (Spec.preimage z).hom r ≠ 0 := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective z
  rw [Spec.preimage_map]
  change φ.hom r ∉ (IsLocalRing.closedPoint F).asIdeal ↔ _
  rw [(IsLocalRing.closedPoint F).asIdeal.eq_bot_of_prime,Ideal.mem_bot]

theorem open_loc : Continuous (loc : Strong.Points ℂ X → X) := by
  apply continuous_def.mpr
  intro U hu
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨R,v,hv,hm,hs⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⟨U,hu⟩) (x := loc z) hz
  refine ⟨range (Strong.push ℂ v),?_,(Strong.embedding v).isOpen_range, (enter v z).mp hm⟩
  rintro _ ⟨w,rfl⟩
  exact hs ⟨loc w,rfl⟩

def read (v : Spec R ⟶ X) (r : R) (z : Strong.Points ℂ X) : ℂ :=
  if h : ∃ w, w ≫ v = z then Strong.value ℂ r h.choose else 0

theorem get (v : Spec R ⟶ X) [IsOpenImmersion v] (r : R)
    (z : Strong.Points ℂ (Spec R)) : read v r (z ≫ v) = Strong.value ℂ r z := by
  have h : ∃ w, w ≫ v = z ≫ v := ⟨z,rfl⟩
  rw [read,dite_eq_left h,(cancel_mono v).mp h.choose_spec]

variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K}

def view (B : AV K) (y : Values B ℂ) := loc (Points.forget B ℂ y)

omit [CharZero K] in
theorem continuous (B : AV K) : Continuous (view B) :=
  open_loc.comp Points.faithful.continuous

variable (Q : GraphMap.Map A B)

def image (z : Holomorphic.V A) := view B (Q.parametrization z)

theorem cont : Continuous (image Q) := (continuous B).comp Q.continuous

def coord (v : Spec R ⟶ B.geometric.G.X.left) (r : R) (z : Holomorphic.V A) : ℂ :=
  read v r (Points.forget B ℂ (Q.parametrization z))

theorem dif (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v]
    (r : R) (z : Holomorphic.V A) (hz : image Q z ∈ range v) :
    DifferentiableAt ℂ (coord Q v r) z := by
  obtain ⟨w,hw⟩ := (enter v (Points.forget B ℂ (Q.parametrization z))).mp hz
  let f := read v r ∘ Points.forget B ℂ
  have h : Translation.Reads v r f := by
    intro y a ha
    rw [show f y = read v r (Points.forget B ℂ y) from rfl,← ha,get]
  apply (Universal.coordinate v r f h (Q.complex z) w hw).comp z
  exact (Q.complex.toContinuousLinearMap).differentiableAt

#print axioms enter
#print axioms basic
#print axioms open_loc
#print axioms dif

theorem hit (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v]
    (r : R) (z : Holomorphic.V A) :
    image Q z ∈ v '' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ↔
      image Q z ∈ range v ∧ coord Q v r z ≠ 0 := by
  let y := Points.forget B ℂ (Q.parametrization z)
  by_cases h : loc y ∈ range v
  · obtain ⟨a,ha⟩ := (enter v y).mp h
    have e : image Q z = v (loc a) := congrArg loc ha.symm
    rw [and_iff_right (show image Q z ∈ range v from h),e]
    have eq : coord Q v r z = (Spec.preimage a).hom r := by
      change read v r y = _
      rw [← ha,get];rfl
    rw [eq,← basic]
    constructor
    · rintro ⟨b,hb,k⟩
      rwa [v.isOpenEmbedding.injective k] at hb
    · exact fun m => ⟨_,m,rfl⟩
  · exact iff_of_false (fun ⟨a,_,e⟩ => h ⟨a,e⟩) (fun e => h e.1)

theorem refineOpen (v : Spec R ⟶ X) {x : X} {U : Set X}
    (op : IsOpen U) (h : x ∈ range v) (hx : x ∈ U) :
    ∃ r : R, x ∈ v '' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      v '' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ U := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,hm,hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show b ∈ v ⁻¹' U from hx) (op.preimage v.continuous)
  exact ⟨a,⟨b,hm,rfl⟩,Set.image_subset_iff.mpr hs⟩

#print axioms hit
#print axioms refineOpen
end Coleman.Reading
end
