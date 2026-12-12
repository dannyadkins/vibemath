import frey_mazur.formal.Flat
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace Coleman
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Order
open scoped TensorProduct
attribute [local instance] specializationOrder

variable {K : Type} [Field K]

theorem dim_iso {X Y : Scheme} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph

theorem dim_coheight (X : Scheme) :
    topologicalKrullDim X = ⨆ x : X, (↑(coheight x) : WithBot ℕ∞) := by
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),krullDim_eq_iSup_coheight]

theorem dim_open {U X : Scheme} (f : U ⟶ X) [IsOpenImmersion f] :
    topologicalKrullDim U ≤ topologicalKrullDim X := by
  rw [dim_coheight,dim_coheight]
  refine iSup_le fun x => le_iSup_of_le (f x) ?_
  exact le_of_eq (congrArg (fun i : ℕ∞ => (↑i : WithBot ℕ∞))
    (coheight_eq_of_isOpenImmersion (x := x) f).symm)

theorem dim_cover {X : Scheme} (𝒰 : X.OpenCover) {b : WithBot ℕ∞}
    (h : ∀ i, topologicalKrullDim (𝒰.X i) ≤ b) : topologicalKrullDim X ≤ b := by
  rw [dim_coheight]
  refine iSup_le fun x => ?_
  obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
  specialize h i
  rw [dim_coheight] at h
  refine le_trans ?_ (le_iSup_of_le y (le_rfl) |>.trans h)
  exact le_of_eq (congrArg (fun i : ℕ∞ => (↑i : WithBot ℕ∞))
    (coheight_eq_of_isOpenImmersion (x := y) (𝒰.f i)))


abbrev space (K : Type) [Field K] (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))

theorem normalize {R : CommRingCat} [Nontrivial R]
    (f : Spec R ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (p : Spec R ⟶ Spec (.of (MvPolynomial (Fin n) K))),
      IsFinite p ∧ Surjective p ∧ p ≫ space K n = f ∧
      topologicalKrullDim (Spec R) = (n : WithBot ℕ∞) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  obtain ⟨n,g,inj,fin⟩ := exists_finite_inj_algHom_of_fg K R
  let p := Spec.map (CommRingCat.ofHom g.toRingHom)
  have hp : IsFinite p := (IsFinite.SpecMap_iff _).mpr fin
  have sp : Surjective p := ⟨RingHom.IsIntegral.comap_surjective
    (RingHom.Finite.to_isIntegral (f := g.toRingHom) fin) inj⟩
  refine ⟨n,p,hp,sp,?_,?_⟩
  · unfold p space
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))
  · refine (dimension_finite_surjective p).trans ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin n) K)).trans (by
    have zero : ringKrullDim K = 0 := by
      apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum K)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,zero,
      zero_add,Nat.card_fin])

theorem dim_space {R : CommRingCat} (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (n : ℕ) :
    topologicalKrullDim (pullback f (space K n) : Scheme) =
      topologicalKrullDim (Spec R) + (n : WithBot ℕ∞) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K _
  erw [dim_iso (pullbackSpecIso K R (MvPolynomial (Fin n) K)),
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change ringKrullDim (R ⊗[K] MvPolynomial (Fin n) K) = _
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv K R).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin]

theorem dim_affine_product {R S : CommRingCat} [Nontrivial S]
    (f : Spec R ⟶ Spec (.of K)) (g : Spec S ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback f g : Scheme) =
      topologicalKrullDim (Spec R) + topologicalKrullDim (Spec S) := by
  obtain ⟨n,p,fin,sur,eq,dim⟩ := normalize g
  rw [dim,← dim_space f n,← eq,← dim_iso (pullbackLeftPullbackSndIso f (space K n) p)]
  exact dimension_finite_surjective (pullback.fst _ p)


theorem dim_natural {X : Scheme} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] [Nonempty X] : ∃ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have aux (i : 𝒰.I₀) : ∃ n : ℕ, topologicalKrullDim (𝒰.X i) ≤ (n : WithBot ℕ∞) := by
    have q (R : CommRingCat) (g : Spec R ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
        ∃ n : ℕ, topologicalKrullDim (Spec R) ≤ (n : WithBot ℕ∞) := by
      by_cases ne : Nonempty (PrimeSpectrum R)
      · have := PrimeSpectrum.nonempty_iff_nontrivial.mp ne
        obtain ⟨n,p,_,_,_,eq⟩ := normalize g
        exact ⟨n,eq.le⟩
      · refine ⟨0,?_⟩
        rw [dim_coheight]
        exact iSup_le fun x => (ne ⟨x⟩).elim
    have hft : LocallyOfFiniteType (𝒰.f i ≫ f) := inferInstance
    exact @q _ (𝒰.f i ≫ f) hft
  choose a ha using aux
  let b := Finset.univ.sup a
  have bound : topologicalKrullDim X ≤ (b : WithBot ℕ∞) := by
    apply dim_cover 𝒰
    intro i
    exact (ha i).trans (Nat.cast_le.mpr (Finset.le_sup (f := a) (Finset.mem_univ i)))
  have ne : topologicalKrullDim X ≠ ⊥ := by
    rw [dim_coheight]
    intro h
    have le := iSup_le_iff.mp h.le (Classical.arbitrary X)
    exact WithBot.coe_ne_bot (le_bot_iff.mp le)
  obtain ⟨v,eq⟩ := WithBot.ne_bot_iff_exists.mp ne
  rw [← eq] at bound ⊢
  have hv : v ≤ (b : ℕ∞) := WithBot.coe_le_coe.mp (by simpa using bound)
  exact ⟨v.toNat,by rw [← WithBot.coe_natCast,ENat.natCast_toNat (hv.trans_lt (ENat.natCast_lt_top b)).ne]⟩

theorem AV.dim_spec (A : AV K) :
    topologicalKrullDim A.G.X.left = (A.dim : WithBot ℕ∞) := by
  have : Nonempty A.G.X.left := ⟨(A.G.X.hom.surjective (IsLocalRing.closedPoint K)).choose⟩
  obtain ⟨n,hn⟩ := dim_natural A.G.X.hom
  unfold dim
  rw [hn,← WithBot.coe_natCast,WithBot.unbotD_coe,ENat.toNat_natCast,WithBot.coe_natCast]

theorem dim_product_le {X Y : Scheme} (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback f g : Scheme) ≤
      topologicalKrullDim X + topologicalKrullDim Y := by
  apply dim_cover (X.affineCover.pullback₂ (pullback.fst f g))
  intro i
  change X.affineCover.I₀ at i
  erw [dim_iso (pullbackRightPullbackFstIso f g (X.affineCover.f i))]
  apply dim_cover (Y.affineCover.pullback₁ (pullback.snd (X.affineCover.f i ≫ f) g))
  intro j
  change Y.affineCover.I₀ at j
  erw [dim_iso (pullbackLeftPullbackSndIso (X.affineCover.f i ≫ f) g (Y.affineCover.f j))]
  have aux (R S : CommRingCat) (a : Spec R ⟶ Spec (.of K)) (b : Spec S ⟶ Spec (.of K))
      [LocallyOfFiniteType a] [LocallyOfFiniteType b] :
      topologicalKrullDim (pullback a b : Scheme) ≤
        topologicalKrullDim (Spec R) + topologicalKrullDim (Spec S) := by
    by_cases ne : Nonempty (PrimeSpectrum S)
    · have := PrimeSpectrum.nonempty_iff_nontrivial.mp ne
      exact (dim_affine_product a b).le
    · rw [dim_coheight]
      exact iSup_le fun z => (ne ⟨pullback.snd a b z⟩).elim
  have hx : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
  have hy : LocallyOfFiniteType (Y.affineCover.f j ≫ g) := inferInstance
  have opx := dim_open (X.affineCover.f i)
  have opy := dim_open (Y.affineCover.f j)
  exact (@aux _ _ (X.affineCover.f i ≫ f) (Y.affineCover.f j ≫ g) hx hy).trans (add_le_add opx opy)

theorem AV.product_dim_le (A B : AV K) : (product A B).dim ≤ A.dim + B.dim := by
  have h : topologicalKrullDim (product A B).G.X.left ≤
      topologicalKrullDim A.G.X.left + topologicalKrullDim B.G.X.left :=
    dim_product_le A.G.X.hom B.G.X.hom
  rw [dim_spec,dim_spec,dim_spec,← Nat.cast_add] at h
  exact Nat.cast_le.mp h

#print axioms AV.dim_spec
#print axioms AV.product_dim_le

open UniformBombieriLang.UniformPoints.PointBounds Module
namespace AV

/-- The two remaining qualitative inputs for the uniform Tate argument
in addition to those used to bound endomorphism rings. -/
theorem tate_of_quotients (input : Count) {g d : ℕ} (data : Local.Family (3*g) d)
    (mult : ∀ (K : Type) [Field K] [NumberField K] (A : AV K) (m : ℕ), 0 < m →
      Cover (m • ident A))
    (quot : ∀ (K : Type) [Field K] [NumberField K] (A : AV K), HasQuotients A) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  scheme_tate input ⟨mult,quot,fun _ _ _ => product_dim_le⟩ data

#print axioms tate_of_quotients
end AV
end Coleman
end
