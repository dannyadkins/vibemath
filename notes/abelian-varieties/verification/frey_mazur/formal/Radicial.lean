import frey_mazur.formal.Infinitesimal

set_option autoImplicit false
noncomputable section
namespace Coleman.Radicial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Order AV
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {X Y : Scheme.{0}} {A B : AV K}

theorem diagonal [IsAlgClosed K] (i : X ⟶ Spec (.of K)) (f : X ⟶ Y)
    [LocallyOfFiniteType i] [LocallyOfFiniteType f] [IsSeparated f]
    (j : Y ⟶ Spec (.of K)) (w : f ≫ j = i)
    (h : ∀ x y : Spec (.of K) ⟶ X, x ≫ i = 𝟙 _ → y ≫ i = 𝟙 _ →
      x ≫ f = y ≫ f → x = y) : UniversallyInjective f := by
  let a := pullback.fst f f
  let b := pullback.snd f f
  have e : a ≫ i = b ≫ i := by
    rw [← w,← Category.assoc,show a ≫ f = b ≫ f from pullback.condition,Category.assoc]
  have := LocallyOfFiniteType.jacobsonSpace (a ≫ i)
  rw [UniversallyInjective.iff_diagonal,surjective_iff,← Set.range_eq_univ]
  let l := pullback.diagonal f
  have cl : IsClosed (Set.range l) := l.isClosedMap.isClosed_range
  apply Set.eq_univ_of_univ_subset
  have dense : Dense (closedPoints ↥(pullback f f : Scheme)) := by
    rw [dense_iff_closure_eq,← Set.univ_inter (closedPoints _),
      JacobsonSpace.closure_inter_closedPoints_eq_closure isOpen_univ.isLocallyClosed,closure_univ]
  apply (dense_iff_closure_eq.mp dense ▸
    (show closure (closedPoints ↥(pullback f f : Scheme)) ⊆ Set.range l from ?_) :
      Set.univ ⊆ Set.range l)
  apply closure_minimal _ cl
  intro x hx
  let t := pointOfClosedPoint (a ≫ i) x hx
  have ht : t ≫ a ≫ i = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have he : t ≫ a = t ≫ b := h _ _ (by rw [Category.assoc,ht])
    (by rw [Category.assoc,← e,ht]) (by
      rw [Category.assoc,Category.assoc,show a ≫ f = b ≫ f from pullback.condition])
  have eq : (t ≫ a) ≫ l = t := by
    apply pullback.hom_ext
    · simp [a,l]
    · simpa [b,l] using he
  refine ⟨(t ≫ a) (IsLocalRing.closedPoint K),?_⟩
  change ((t ≫ a) ≫ l) (IsLocalRing.closedPoint K) = x
  rw [eq]
  exact pointOfClosedPoint_apply _ _ _ _

attribute [local instance] specializationOrder in
theorem onto [IrreducibleSpace X] [IrreducibleSpace Y] (a : X ⟶ Y) [IsFinite a]
    (finite : topologicalKrullDim Y ≠ ⊤)
    (le : topologicalKrullDim Y ≤ topologicalKrullDim X) : Surjective a := by
  have strict : StrictMono a := by
    intro x y h
    have sp : y ⤳ x := h.le
    have ne : a x ≠ a y := by
      intro he
      exact h.ne ((a.isDiscrete_preimage_singleton (a y)).eq_of_specializes sp rfl he).symm
    exact lt_of_le_of_ne (show a y ⤳ a x from sp.map a.continuous) ne
  have dim (Z : Scheme.{0}) [IrreducibleSpace Z] :
      topologicalKrullDim Z = ↑(height (genericPoint Z)) := by
    unfold topologicalKrullDim
    rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z)),krullDim_eq_iSup_height]
    exact le_antisymm (iSup_le fun z => WithBot.coe_le_coe.mpr
      (height_mono (genericPoint_specializes z))) (le_iSup (fun z : Z => (↑(height z) : WithBot ℕ∞)) (genericPoint Z))
  rw [dim Y,dim X,WithBot.coe_le_coe] at le
  rw [dim Y] at finite
  have bound : height (genericPoint Y) < ⊤ := by
    exact WithBot.coe_lt_coe.mp (lt_top_iff_ne_top.mpr finite)
  have e : a (genericPoint X) = genericPoint Y := by
    by_contra h
    have k : a (genericPoint X) ≤ genericPoint Y := genericPoint_specializes _
    exact (height_strictMono (lt_of_le_of_ne k h) ((height_mono k).trans_lt bound)).not_ge
      (le.trans (height_le_height_apply_of_strictMono a strict _))
  constructor
  intro y
  obtain ⟨x,_,hx⟩ := a.isClosedMap.specializingMap.closure_singleton_subset (genericPoint X)
    (specializes_iff_mem_closure.mp
      (show a (genericPoint X) ⤳ y from e.symm ▸ genericPoint_specializes y))
  exact ⟨x,hx⟩

#print axioms diagonal
#print axioms onto

theorem scheme [CharZero K] [IsAlgClosed K] (q : A.Hom B)
    (dim : A.dim = B.dim) (inj : Function.Injective (pts q)) :
    let f := (raw q).hom.hom.left
    IsFinite f ∧ Surjective f ∧ Flat f ∧ UniversallyInjective f := by
  let f := (raw q).hom.hom.left
  have w : f ≫ B.G.X.hom = A.G.X.hom := Over.w _
  have : IsProper (f ≫ B.G.X.hom) := by rw [w];infer_instance
  have := IsProper.of_comp f B.G.X.hom
  have un : UniversallyInjective f := by
    apply diagonal A.G.X.hom f B.G.X.hom w
    intro x y hx hy h
    let t := (base K).hom
    have : IsIso (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := (ConcreteCategory.isIso_iff_bijective
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).mpr
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    have : IsIso t := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
    let a : A.Points := Additive.ofMul (Over.homMk (t ≫ x) (by rw [Category.assoc,hx,Category.comp_id]))
    let b : A.Points := Additive.ofMul (Over.homMk (t ≫ y) (by rw [Category.assoc,hy,Category.comp_id]))
    have e : pts q a = pts q b := by
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change (t ≫ x) ≫ f = (t ≫ y) ≫ f
      rw [Category.assoc,Category.assoc,h]
    exact (cancel_epi t).mp (congrArg (fun z : A.Points => (Additive.toMul z).left) (inj e))
  have fin := IsFinite.of_isProper_of_locallyQuasiFinite f
  have := integral_source A
  have := integral_source B
  have sur := onto f (by
    rw [dim_spec,← WithBot.coe_natCast]
    exact fun eq => (ENat.natCast_lt_top B.dim).ne (WithBot.coe_injective eq))
      (by rw [dim_spec,dim_spec,dim])
  have sm := smooth_hom q
  exact ⟨fin,sur,inferInstanceAs (Flat (raw q).hom.hom.left),un⟩

#print axioms scheme
end Coleman.Radicial
end
