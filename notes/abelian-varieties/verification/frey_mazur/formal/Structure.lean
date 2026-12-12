import frey_mazur.formal.Smooth
import frey_mazur.formal.Compact
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Structure
open AV CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Order
open scoped TensorProduct
attribute [local instance] specializationOrder
variable {K L : Type} [Field K] [Field L]

/-- The trivial group as a zero-dimensional abelian variety. -/
def unitVariety (K : Type) [Field K] : AV K where
  G := Grp.trivial _
  proper := by
    change IsProper (𝟙 (Spec (.of K)))
    infer_instance
  integral := by
    change GeometricallyIntegral (𝟙 (Spec (.of K)))
    constructor
    intro k _ y Z u v hp
    have : IsIso v := hp.isIso_snd_of_isIso
    have : Nonempty Z := ⟨inv v (IsLocalRing.closedPoint k)⟩
    exact isIntegral_of_isOpenImmersion v

theorem smooth [CharZero K] [IsAlgClosed K] (A : AV K) : AlgebraicGeometry.Smooth A.G.X.hom := by
  let u : A.Hom (unitVariety K) := 0
  have e : (raw u).hom.hom.left = A.G.X.hom := by
    have h := Over.w (raw u).hom.hom
    change (raw u).hom.hom.left ≫ 𝟙 _ = _ at h
    rwa [Category.comp_id] at h
  have sur : Surjective A.G.X.hom := inferInstance
  have : Surjective (raw u).hom.hom.left := e.symm ▸ sur
  have : IsLocallyNoetherian (Spec (.of K)) := inferInstance
  have lp : LocallyOfFinitePresentation A.G.X.hom := inferInstance
  have : LocallyOfFinitePresentation (raw u).hom.hom.left := e.symm ▸ lp
  exact e ▸ smooth_over_closure u

#print axioms smooth

theorem dim_field_space (f : Spec (.of L) ⟶ Spec (.of K)) (n : ℕ) :
    topologicalKrullDim (pullback f (space K n) : Scheme) = (n : WithBot ℕ∞) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let _ := φ.hom.toAlgebra
  erw [dim_iso (pullbackSpecIso K L (MvPolynomial (Fin n) K)),
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (L ⊗[K] MvPolynomial (Fin n) K) = _
  have zero : ringKrullDim L = 0 := by
    apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum L)
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv K L).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin,zero,zero_add]

theorem dim_base_affine {R : CommRingCat} [Nontrivial R] (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (j : Spec (.of L) ⟶ Spec (.of K)) :
    topologicalKrullDim (pullback f j : Scheme) = topologicalKrullDim (Spec R) := by
  obtain ⟨n,p,fin,sur,eq,dim⟩ := normalize f
  rw [dim_iso (pullbackSymmetry f j),dim,← dim_field_space j n,← eq,
    ← dim_iso (pullbackLeftPullbackSndIso j (space K n) p)]
  exact dimension_finite_surjective (pullback.fst _ p)

#print axioms dim_field_space
#print axioms dim_base_affine

theorem dim_base_affine' {R : CommRingCat} (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (j : Spec (.of L) ⟶ Spec (.of K)) :
    topologicalKrullDim (pullback f j : Scheme) = topologicalKrullDim (Spec R) := by
  by_cases ne : Nonempty (PrimeSpectrum R)
  · have := PrimeSpectrum.nonempty_iff_nontrivial.mp ne
    exact dim_base_affine f j
  rw [dim_coheight,dim_coheight]
  exact le_antisymm (iSup_le fun x => (ne ⟨pullback.fst f j x⟩).elim)
    (iSup_le fun x => (ne ⟨x⟩).elim)

theorem extension {X : Scheme} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (j : Spec (.of L) ⟶ Spec (.of K)) :
    topologicalKrullDim (pullback f j : Scheme) = topologicalKrullDim X := by
  have e (i : X.affineCover.I₀) :
      topologicalKrullDim (pullback (X.affineCover.f i ≫ f) j : Scheme) =
        topologicalKrullDim (X.affineCover.X i) := by
    have h : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
    exact @dim_base_affine' K L _ _ _ (X.affineCover.f i ≫ f) h j
  apply le_antisymm
  · apply dim_cover (X.affineCover.pullback₂ (pullback.fst f j))
    intro i
    change X.affineCover.I₀ at i
    erw [dim_iso (pullbackRightPullbackFstIso f j (X.affineCover.f i)),e i]
    exact dim_open (X.affineCover.f i)
  apply dim_cover X.affineCover
  intro i
  rw [← e i,← dim_iso (pullbackRightPullbackFstIso f j (X.affineCover.f i))]
  exact dim_open (pullback.snd (X.affineCover.f i) (pullback.fst f j))

theorem dimension (A : AV K) : A.geometric.dim = A.dim := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  exact congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat) (extension A.G.X.hom j)

#print axioms extension
#print axioms dimension

/-- A flat quasi-finite map preserves the length of specialization
chains ending at a given point. -/
theorem local_dimension {R S : CommRingCat} (f : Spec R ⟶ Spec S)
    [Flat f] [LocallyQuasiFinite f] (x : Spec R) :
    coheight x = coheight (f x) := by
  have lifts : GeneralizingMap f := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective f
    exact RingHom.Flat.generalizingMap_comap (HasRingHomProperty.Spec_iff.mp ‹Flat (Spec.map φ)›)
  have strict : StrictMono f := by
    intro a b h
    have sp : b ⤳ a := h.le
    have ne : f a ≠ f b := by
      intro he
      exact h.ne ((f.isDiscrete_preimage_singleton (f b)).eq_of_specializes sp rfl he).symm
    exact lt_of_le_of_ne (show f b ⤳ f a from sp.map f.continuous) ne
  apply coheight_eq_of_strictMono _ strict
  intro a b h
  obtain ⟨z,hz,e⟩ := lifts (show b ⤳ f a from h.le)
  exact ⟨z,lt_of_le_of_ne (show a ≤ z from hz) (fun eq => h.ne ((congrArg f eq).trans e)),e⟩

theorem uniform {X : Scheme} [JacobsonSpace X] (x : X)
    (h : ∀ y : X, IsClosed {y} → ∃ f : X ⟶ X, IsOpenImmersion f ∧ f y = x) :
    topologicalKrullDim X = (↑(coheight x) : WithBot ℕ∞) := by
  rw [dim_coheight]
  refine le_antisymm (iSup_le fun z => ?_) (le_iSup (fun y : X => (↑(coheight y) : WithBot ℕ∞)) x)
  have ne : (closure ({z} : Set X)).Nonempty := ⟨z,subset_closure rfl⟩
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints ne isClosed_closure.isLocallyClosed
  obtain ⟨f,hf,rfl⟩ := h y hc
  exact WithBot.coe_le_coe.mpr ((coheight_anti
    (show y ≤ z from specializes_iff_mem_closure.mpr hy)).trans
    (coheight_eq_of_isOpenImmersion (x := y) f).symm.le)

open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
set_option backward.isDefEq.respectTransparency false in
theorem group_dimension [IsAlgClosed K] (A : AV K) (x : A.G.X.left) (hx : IsClosed {x}) :
    topologicalKrullDim A.G.X.left = (↑(coheight x) : WithBot ℕ∞) := by
  have := LocallyOfFiniteType.jacobsonSpace A.G.X.hom
  apply uniform
  intro y hy
  let a : 𝟙_ _ ⟶ A.G.X :=
    Over.homMk _ ((pointEquivClosedPoint A.G.X.hom).symm ⟨y,hy⟩).2
  let b : 𝟙_ _ ⟶ A.G.X :=
    Over.homMk _ ((pointEquivClosedPoint A.G.X.hom).symm ⟨x,hx⟩).2
  let c := a⁻¹ * b
  let e := (GrpObj.mulRight c).hom
  have ea : a ≫ e = b := by
    have eq : a ≫ e = a*c := by
      change a ≫ lift (𝟙 _) (toUnit _ ≫ c) ≫ μ = a*c
      rw [comp_lift_assoc,Category.comp_id,comp_toUnit_assoc,toUnit_unit,Category.id_comp]
      rfl
    rw [eq]
    exact mul_inv_cancel_left a b
  refine ⟨e.left,inferInstance,?_⟩
  simpa [a,b,pointEquivClosedPoint] using congr(($ea).left (IsLocalRing.closedPoint K))

#print axioms local_dimension
#print axioms group_dimension

open MvPolynomial
variable {n : ℕ}
local notation "P" => MvPolynomial (Fin n) K
local notation "T" => Spec (CommRingCat.of (MvPolynomial (Fin n) K))

def translate (v : Fin n → K) : P →ₐ[K] P := aeval (fun i => X i + C (v i))

theorem translate_cancel (v : Fin n → K) :
    (translate v).comp (translate (-v)) = AlgHom.id K P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [translate]

def shift (v : Fin n → K) : T ⟶ T :=
  Spec.map (CommRingCat.ofHom (translate v).toRingHom)

theorem shift_cancel (v : Fin n → K) : shift v ≫ shift (-v) = 𝟙 _ := by
  rw [shift,shift,← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((translate v).comp (translate (-v))).toRingHom) = _
  rw [translate_cancel]
  exact Spec.map_id _

instance iso_shift (v : Fin n → K) : IsIso (shift v) :=
  ⟨shift (-v),shift_cancel v,by simpa using shift_cancel (-v)⟩

theorem transitive (a b : Spec (.of K) ⟶ T) (ha : a ≫ space K n = 𝟙 _)
    (hb : b ≫ space K n = 𝟙 _) : ∃ v : Fin n → K, a ≫ shift v = b := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective a
  obtain ⟨g,rfl⟩ := Spec.map_surjective b
  have c (u : CommRingCat.of P ⟶ CommRingCat.of K)
      (h : Spec.map u ≫ space K n = 𝟙 _) (x : K) : u.hom (C x) = x := by
    rw [space,← Spec.map_comp,← Spec.map_id] at h
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x
  let v (i : Fin n) := g.hom (X i) - f.hom (X i)
  refine ⟨v,?_⟩
  rw [shift,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change f.hom.comp (translate v).toRingHom = g.hom
  apply MvPolynomial.ringHom_ext
  · intro r
    change f.hom (translate v (C r)) = _
    simp [translate,c f ha,c g hb]
  · intro i
    change f.hom (translate v (X i)) = _
    simp [translate,c f ha,v]

local instance ft : LocallyOfFiniteType (space K n) := by
  apply (HasRingHomProperty.Spec_iff («P» := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem poly_dimension [IsAlgClosed K] (x : T) (hx : IsClosed {x}) :
    (↑(coheight x) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
  have := LocallyOfFiniteType.jacobsonSpace (space K n)
  have u : topologicalKrullDim (T) = (↑(coheight x) : WithBot ℕ∞) := by
    apply uniform
    intro y hy
    obtain ⟨v,e⟩ := transitive _ _ (pointOfClosedPoint_comp (space K n) y hy)
      (pointOfClosedPoint_comp (space K n) x hx)
    refine ⟨shift v,inferInstance,?_⟩
    have w : shift v (pointOfClosedPoint (space K n) y hy (IsLocalRing.closedPoint K)) =
        pointOfClosedPoint (space K n) x hx (IsLocalRing.closedPoint K) :=
      congrArg (fun a : Spec (.of K) ⟶ T => a (IsLocalRing.closedPoint K)) e
    erw [pointOfClosedPoint_apply,pointOfClosedPoint_apply] at w
    exact w
  erw [← u,PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim P]
  have zero : ringKrullDim K = 0 := by
    apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum K)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin,zero,zero_add]

#print axioms transitive
#print axioms poly_dimension

theorem chart_dimension [IsAlgClosed K] (A : AV K) {R : CommRingCat}
    (v : Spec R ⟶ A.G.X.left) [IsOpenImmersion v] (p : Spec R ⟶ T)
    [Flat p] [LocallyQuasiFinite p] (x : Spec (.of K) ⟶ Spec R)
    (h : (x ≫ v) ≫ A.G.X.hom = 𝟙 _) (k : (x ≫ p) ≫ space K n = 𝟙 _) :
    A.dim = n := by
  let z := x (IsLocalRing.closedPoint K)
  have c : IsClosed {v z} := (pointEquivClosedPoint A.G.X.hom ⟨x ≫ v,h⟩).property
  have d : IsClosed {p z} := (pointEquivClosedPoint (space K n) ⟨x ≫ p,k⟩).property
  have e : (A.dim : WithBot ℕ∞) = n := by
    calc
      _ = topologicalKrullDim A.G.X.left := (dim_spec A).symm
      _ = (↑(coheight (v z)) : WithBot ℕ∞) := group_dimension A _ c
      _ = (↑(coheight z) : WithBot ℕ∞) := congrArg _ (coheight_eq_of_isOpenImmersion v)
      _ = (↑(coheight (p z)) : WithBot ℕ∞) := congrArg _ (local_dimension p z)
      _ = _ := poly_dimension (p z) d
  exact_mod_cast e

#print axioms chart_dimension

/-- The selected point lies on an affine open standard étale over a
polynomial algebra on precisely the required number of variables. -/
structure Patch (A : AV K) (x : Spec (.of K) ⟶ A.G.X.left) (n : ℕ) where
  R : CommRingCat.{0}
  [alg : Algebra K R]
  [poly : Algebra (MvPolynomial (Fin n) K) R]
  [tower : IsScalarTower K (MvPolynomial (Fin n) K) R]
  [std : Algebra.IsStandardEtale (MvPolynomial (Fin n) K) R]
  v : Spec R ⟶ A.G.X.left
  [op : IsOpenImmersion v]
  base : v ≫ A.G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap K R))
  y : Spec (.of K) ⟶ Spec R
  lifts : y ≫ v = x

attribute [instance] Patch.alg Patch.poly Patch.tower Patch.std Patch.op

theorem Patch.size [IsAlgClosed K] {A : AV K} {x : Spec (.of K) ⟶ A.G.X.left}
    (C : Patch A x n) (hx : x ≫ A.G.X.hom = 𝟙 _) : A.dim = n := by
  let p : Spec C.R ⟶ T := Spec.map (CommRingCat.ofHom (algebraMap P C.R))
  have : Etale p := by
    apply (HasRingHomProperty.Spec_iff («P» := @Etale)).mpr
    exact RingHom.etale_algebraMap.mpr inferInstance
  have w : p ≫ space K n = C.v ≫ A.G.X.hom := by
    rw [C.base,show p = Spec.map (CommRingCat.ofHom (algebraMap P C.R)) from rfl,
      space,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K P C.R).symm
  have : LocallyQuasiFinite p := quasi_unram p
  exact chart_dimension A C.v p C.y (by rw [C.lifts,hx])
    (by rw [Category.assoc,w,← Category.assoc,C.lifts,hx])

theorem cut {R : CommRingCat} (x : Spec (.of K) ⟶ Spec R)
    (s : R) (hs : s ∉ (x (IsLocalRing.closedPoint K)).asIdeal) :
    ∃ y : Spec (.of K) ⟶ Spec (.of (Localization.Away s)),
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) = x := by
  let v := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  have h : Set.range x ⊆ Set.range v := by
    rintro _ ⟨p,rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]
    change _ ∈ v.opensRange
    rw [show v.opensRange = PrimeSpectrum.basicOpen s from Scheme.Hom.opensRange_localizationAway s]
    exact hs
  exact ⟨_,IsOpenImmersion.lift_fac _ _ h⟩

#print axioms Patch.size
#print axioms cut

theorem obtain_patch [CharZero K] [IsAlgClosed K] (A : AV K)
    (x : Spec (.of K) ⟶ A.G.X.left) (hx : x ≫ A.G.X.hom = 𝟙 _) :
    Nonempty (Patch A x A.dim) := by
  obtain ⟨R,v,hv,mem,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x (IsLocalRing.closedPoint K) ∈ (⊤ : A.G.X.left.Opens) from trivial)
  have h : Set.range x ⊆ Set.range v := by
    rintro _ ⟨p,rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]
    exact mem
  let y := IsOpenImmersion.lift v x h
  let p : PrimeSpectrum R := y (IsLocalRing.closedPoint K)
  have : AlgebraicGeometry.Smooth A.G.X.hom := smooth A
  have sm : AlgebraicGeometry.Smooth (v ≫ A.G.X.hom) := inferInstance
  obtain ⟨a,ha⟩ := Spec.map_surjective (v ≫ A.G.X.hom)
  rw [← ha] at sm
  let _ := a.hom.toAlgebra
  have : Algebra.Smooth K R := RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp sm)
  obtain ⟨s,hs,m,alg,tower,et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p.asIdeal)
  obtain ⟨z,hz⟩ := cut y s hs
  let i := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  have w : (i ≫ v) ≫ A.G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away s))) := by
    rw [Category.assoc,← ha,show i = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) from rfl,← Spec.map_comp]
    congr 1
  have l : z ≫ i ≫ v = x := by rw [← Category.assoc,hz];exact IsOpenImmersion.lift_fac _ _ h
  let C : Patch A x m := {
    R := .of (Localization.Away s)
    alg := inferInstanceAs (Algebra K (Localization.Away s))
    poly := alg
    tower := tower
    std := et
    v := i ≫ v
    base := w
    y := z
    lifts := l }
  exact ⟨(C.size hx).symm ▸ C⟩

#print axioms obtain_patch
end Coleman.Structure
end
