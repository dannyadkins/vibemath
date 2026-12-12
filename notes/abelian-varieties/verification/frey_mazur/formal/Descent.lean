import frey_mazur.formal.Local
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Order Module
open UniformBombieriLang.UniformPoints.PointBounds

attribute [local instance] specializationOrder in
theorem dim_eq_of_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [T0Space Y] [QuasiSober X] [QuasiSober Y]
    (f : X → Y) (continuous : Continuous f) (closed : IsClosedMap f)
    (onto : Function.Surjective f) (disc : ∀ y, _root_.IsDiscrete (f ⁻¹' {y})) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have strict : StrictMono f := by
    intro x y h
    have sp : y ⤳ x := h.le
    have ne : f x ≠ f y := by
      intro he
      exact h.ne ((disc (f y)).eq_of_specializes sp rfl he).symm
    exact lt_of_le_of_ne (show f y ⤳ f x from sp.map continuous) ne
  have lift : ∀ x y, y < f x → ∃ z, z < x ∧ f z = y := by
    intro x y h
    have sp : f x ⤳ y := h.le
    obtain ⟨z,hz,he⟩ := closed.specializingMap.closure_singleton_subset x
      (specializes_iff_mem_closure.mp sp)
    have le : z ≤ x := specializes_iff_mem_closure.mpr hz
    exact ⟨z,lt_of_le_of_ne le (fun eq => h.ne (he.symm.trans (congrArg f eq))),he⟩
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    krullDim_eq_iSup_height,krullDim_eq_iSup_height]
  simp_rw [height_eq_of_strictMono f strict lift]
  exact onto.iSup_comp (fun y => (↑(height y) : WithBot ℕ∞))

theorem dimension_finite_surjective {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  dim_eq_of_discrete f f.continuous f.isClosedMap f.surjective f.isDiscrete_preimage_singleton

theorem AV.dimension_extend {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : AV K) :
    (A.extendField (algebraMap K L)).dim = A.dim := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let _ : IsFinite f := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr inferInstance
  let _ : Surjective f := by unfold f; infer_instance
  have eq := dimension_finite_surjective (pullback.fst A.G.X.hom f)
  exact congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat) eq

#print axioms AV.dimension_extend


variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    [IsGalois K F]

/-- The degree of the fixed field of the kernel is exactly the
order of the image. No uniformity in the auxiliary field F is needed. -/
theorem degree_of_image {G : Type} [Group G] (a : (F ≃ₐ[K] F) →* G) :
    finrank ℚ (IntermediateField.fixedField a.ker) = finrank ℚ K * Nat.card a.range := by
  let L := IntermediateField.fixedField a.ker
  have eq : finrank K L = Nat.card a.range := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank L F from finrank_pos)
    rw [Module.finrank_mul_finrank]
    change finrank K F = Nat.card a.range * finrank (IntermediateField.fixedField a.ker) F
    rw [IntermediateField.finrank_fixedField_eq_card,Nat.mul_comm,Subgroup.card_ker_mul_card_range,
      IsGalois.card_aut_eq_finrank]
  exact (Module.finrank_mul_finrank ℚ K L).symm.trans (congrArg (fun n => finrank ℚ K * n) eq)

namespace AV

/-- A finite Galois field of definition, without any degree bound.
The only descent condition is that invariant geometric maps descend to
the relevant intermediate field. The representation may have a kernel. -/
def FieldData : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AV K),
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (α : (F ≃ₐ[K] F) →* (A.geometric.EndRing ≃ₗ[ℤ] A.geometric.EndRing))
      (ρ : A.geometric.EndRing →+* Rect (2*A.dim) (2*A.dim)),
      Function.Injective ρ ∧
      ∀ L : IntermediateField K F, ∃ i : (A.extendField (algebraMap K L)).EndRing →+*
        A.geometric.EndRing, Function.Injective i ∧
        ∀ x, (∀ g ∈ L.fixingSubgroup, α g x = x) → ∃ y, i y = x

theorem FieldData.descent (data : FieldData) : Descent := by
  classical
  intro K _ _ A
  obtain ⟨F,field,nf,alg,gal,α,ρ,inj,fixed⟩ := data K A
  let L := IntermediateField.fixedField α.ker
  obtain ⟨i,ii,hi⟩ := fixed L
  have onto : Function.Surjective i := by
    intro x
    apply hi
    intro g hg
    have ker : g ∈ α.ker := (IntermediateField.fixingSubgroup_fixedField α.ker) ▸ hg
    have eq : α g = 1 := ker
    rw [eq]
    rfl
  let iso := (RingEquiv.ofBijective i ⟨ii,onto⟩).symm
  let _ : Fintype α.range := Fintype.ofFinite _
  let a : α.range →* Module.End ℤ A.geometric.EndRing :=
    { toFun := fun g => g.val.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have ia : Function.Injective a := by
    intro g h eq
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x => DFunLike.congr_fun eq x
  obtain ⟨r,⟨B⟩⟩ := matrix_basis ρ.toAddMonoidHom inj
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  have rank := LinearMap.finrank_le_finrank_of_injective
    (f := ρ.toAddMonoidHom.toIntLinearMap) inj
  rw [Module.finrank_eq_card_basis B,Fintype.card_fin] at rank
  refine ⟨L,inferInstance,inferInstance,algebraMap K L,α.range,inferInstance,inferInstance,
    a,r,ia,?_,⟨B⟩,?_,dimension_extend A,⟨iso⟩⟩
  · refine rank.trans ?_
    simp only [Rect,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin]
    exact le_of_eq (by ring)
  · rw [← Nat.card_eq_fintype_card]
    exact le_of_eq (degree_of_image α)

#print axioms FieldData.descent
end AV

namespace AV
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

theorem integral_comp {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S)
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f]
    [GeometricallyIntegral g] [LocallyOfFiniteType g] :
    GeometricallyIntegral (f ≫ g) := by
  constructor
  intro k _ y Z u v hp
  let h := IsPullback.of_hasPullback g y
  let z := h.lift (u ≫ f) v (by rw [Category.assoc,hp.w])
  have hh : IsPullback u z f (pullback.fst g y) := hp.of_bot' h
  have : GeometricallyIntegral z :=
    MorphismProperty.of_isPullback hh (inferInstance : GeometricallyIntegral f)
  have : Flat z := MorphismProperty.of_isPullback hh (inferInstance : Flat f)
  have : UniversallyOpen z :=
    MorphismProperty.of_isPullback hh (inferInstance : UniversallyOpen f)
  have : IsIntegral (pullback g y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := g)) k y
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian z

variable {K : Type} [Field K] (A B : AV K)

def product : AV K where
  G := A.G ⊗ B.G
  proper := by
    change IsProper (pullback.fst A.G.X.hom B.G.X.hom ≫ A.G.X.hom)
    infer_instance
  integral := by
    change GeometricallyIntegral (pullback.fst A.G.X.hom B.G.X.hom ≫ A.G.X.hom)
    apply integral_comp

def i₁ : A.Hom (product A B) :=
  Additive.ofMul (lift (𝟙 A.G) (raw (0 : A.Hom B)))
def i₂ : B.Hom (product A B) :=
  Additive.ofMul (lift (raw (0 : B.Hom A)) (𝟙 B.G))
def π₁ : (product A B).Hom A := Additive.ofMul (fst A.G B.G)
def π₂ : (product A B).Hom B := Additive.ofMul (snd A.G B.G)

theorem left_left : comp (π₁ A B) (i₁ A B) = ident A :=
  raw_inj (lift_fst (𝟙 A.G) (raw (0 : A.Hom B)))
theorem right_left : comp (π₂ A B) (i₁ A B) = 0 :=
  raw_inj (lift_snd (𝟙 A.G) (raw (0 : A.Hom B)))
theorem left_right : comp (π₁ A B) (i₂ A B) = 0 :=
  raw_inj (lift_fst (raw (0 : B.Hom A)) (𝟙 B.G))
theorem right_right : comp (π₂ A B) (i₂ A B) = ident B :=
  raw_inj (lift_snd (raw (0 : B.Hom A)) (𝟙 B.G))

variable {A B}

theorem pts_zero_hom (x : A.Points) : pts (0 : A.Hom B) x = 0 :=
  map_zero (evaluate x)

theorem pts_ident (x : A.Points) : pts (ident A) x = x := pts_one x

def pair (x : A.Points) (y : B.Points) : (product A B).Points :=
  pts (i₁ A B) x + pts (i₂ A B) y

theorem fst_pair (x : A.Points) (y : B.Points) : pts (π₁ A B) (pair x y) = x := by
  rw [pair,map_add,← pts_comp,← pts_comp,left_left,left_right,pts_ident,pts_zero_hom,add_zero]

theorem snd_pair (x : A.Points) (y : B.Points) : pts (π₂ A B) (pair x y) = y := by
  rw [pair,map_add,← pts_comp,← pts_comp,right_left,right_right,pts_ident,pts_zero_hom,zero_add]

theorem pair_inj {x x' : A.Points} {y y' : B.Points} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro eq
    exact ⟨by simpa only [fst_pair] using congrArg (pts (π₁ A B)) eq,
      by simpa only [snd_pair] using congrArg (pts (π₂ A B)) eq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem action_pts (s : Gal K) (a : A.Hom B) (x : A.Points) :
    action B s (pts a x) = pts a (action A s x) :=
  congrArg Additive.ofMul
    (Category.assoc (sourceMap s) (Additive.toMul x) (raw a).hom.hom).symm

theorem action_pair (s : Gal K) (x : A.Points) (y : B.Points) :
    action (product A B) s (pair x y) = pair (action A s x) (action B s y) := by
  rw [pair,map_add,action_pts,action_pts,pair]

theorem pair_proj (z : (product A B).Points) :
    pair (pts (π₁ A B) z) (pts (π₂ A B) z) = z := by
  apply Additive.toMul.injective
  change (_ : base K ⟶ A.G.X ⊗ B.G.X) = _
  apply CartesianMonoidalCategory.hom_ext
  · exact congrArg Additive.toMul (fst_pair _ _)
  · exact congrArg Additive.toMul (snd_pair _ _)

end AV

namespace AV
open MonObj GrpObj

variable {K : Type} [Field K] {A B : AV K} {n : ℕ}

def graphPoints (f : A.torsion n →+ B.torsion n) :
    A.torsion n →+ (product A B).Points where
  toFun t := pair t.val (f t).val
  map_zero' := by rw [map_zero]; change pair (0 : A.Points) (0 : B.Points) = 0; simp [pair]
  map_add' t u := by
    rw [map_add]
    change pair (t.val + u.val) ((f t).val + (f u).val) = _
    simp only [pair,map_add]
    abel

def Stable (H : AddSubgroup A.Points) : Prop :=
  ∀ s : Gal K, ∀ x ∈ H, action A s x ∈ H

theorem graph_stable (f : A.torsion n →+ B.torsion n) (hf : Equivariant f) :
    Stable (graphPoints f).range := by
  rintro s _ ⟨t,rfl⟩
  refine ⟨act s t,?_⟩
  change pair (act s t).val (f (act s t)).val = action _ _ (pair _ _)
  rw [action_pair,hf]
  rfl

/-- General quotient existence for stable finite subgroups. -/
def HasQuotients (A : AV K) : Prop :=
  ∀ H : AddSubgroup A.Points, Set.Finite (H : Set A.Points) → Stable H →
    ∃ (Q : AV K) (q : A.Hom Q),
      IsFinite (raw q).hom.hom.left ∧ Surjective (raw q).hom.hom.left ∧
      ∀ z, pts q z = 0 ↔ z ∈ H

theorem graph_quotient (mult : Multiplication A) (hn : 0 < n)
    (f : A.torsion n →+ B.torsion n) (hf : Equivariant f)
    (quot : HasQuotients (product A B)) :
    ∃ (Q : AV K) (q : (product A B).Hom Q), Q.dim = (product A B).dim ∧
      ∀ x y, pts q (pair x y) = 0 ↔ ∃ t : A.torsion n, t.val = x ∧ (f t).val = y := by
  let _ : Finite (A.torsion n) := (mult.finite n hn).to_subtype
  obtain ⟨Q,q,fin,sur,ker⟩ := quot (graphPoints f).range
    (Set.finite_range (graphPoints f)) (graph_stable f hf)
  have eq := dimension_finite_surjective (raw q).hom.hom.left
  refine ⟨Q,q,congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat) eq.symm,?_⟩
  intro x y
  rw [ker]
  change (∃ t : A.torsion n, pair t.val (f t).val = pair x y) ↔ _
  simp only [pair_inj]

theorem extend_graph (mult : Multiplication A) (hn : 0 < n)
    (f : A.torsion n →+ B.torsion n) (hf : Equivariant f)
    (quot : HasQuotients (product A B))
    (dim : ∀ C D : AV K, (product C D).dim ≤ C.dim + D.dim) :
    ∃ (Y : AV K) (a : A.Hom Y) (k j : B.Hom Y) (l : Y.Hom B),
      Y.dim ≤ A.dim + 2 * B.dim ∧ comp l j = ident B ∧
      ∀ x y, pts a x + pts k y = 0 ↔ ∃ t : A.torsion n, t.val = x ∧ (f t).val = y := by
  obtain ⟨Q,q,hq,ker⟩ := graph_quotient mult hn f hf quot
  refine ⟨product Q B, comp (i₁ Q B) (comp q (i₁ A B)), comp (i₁ Q B) (comp q (i₂ A B)),
    i₂ Q B,π₂ Q B,?_,right_right Q B,?_⟩
  · have := dim A B
    have := dim Q B
    omega
  intro x y
  rw [pts_comp,pts_comp,pts_comp,pts_comp,← map_add,← map_add,← ker]
  change pts (i₁ Q B) (pts q (pair x y)) = 0 ↔ _
  constructor
  · intro hz
    have eq := congrArg (pts (π₁ Q B)) hz
    rwa [← pts_comp,left_left,pts_ident,map_zero] at eq
  · intro hz
    rw [hz,map_zero]

#print axioms extend_graph

end AV

open MonObj GrpObj

section
variable {X : Scheme} {k : Type} [Field k] [IsAlgClosed k]

theorem finite_sections (f : X ⟶ Spec (.of k)) [IsFinite f] [Surjective f] :
    Finite {p : Spec (.of k) ⟶ X // p ≫ f = 𝟙 _} ∧
    Nonempty {p : Spec (.of k) ⟶ X // p ≫ f = 𝟙 _} := by
  let o := IsLocalRing.closedPoint k
  have all : f ⁻¹' {o} = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim (f x) o
  have : Finite X := Set.finite_univ_iff.mp (all ▸ f.finite_preimage_singleton o)
  have : DiscreteTopology X := isDiscrete_univ_iff.mp (all ▸ f.isDiscrete_preimage_singleton o)
  obtain ⟨x,_⟩ := f.surjective o
  exact ⟨Finite.of_injective _ (pointEquivClosedPoint f).injective,
    ⟨(pointEquivClosedPoint f).symm ⟨x,isClosed_singleton⟩⟩⟩
end

namespace AV

variable {K : Type} [Field K] {A B : AV K} (a : A.Hom B)

def fibreEquiv (y : B.Points) :
    {x : A.Points // pts a x = y} ≃
    {p : (base K).left ⟶ pullback (raw a).hom.hom.left (Additive.toMul y).left //
      p ≫ pullback.snd _ _ = 𝟙 _} where
  toFun x := ⟨pullback.lift (Additive.toMul x.val).left (𝟙 _)
    (by rw [Category.id_comp]; exact congrArg (fun u : B.Points => (Additive.toMul u).left) x.property),
    pullback.lift_snd ..⟩
  invFun z := ⟨Additive.ofMul (Over.homMk (z.val ≫ pullback.fst _ _) (by
    rw [Category.assoc,← Over.w (raw a).hom.hom,← Category.assoc (pullback.fst _ _),
      pullback.condition,Category.assoc,Over.w,← Category.assoc,z.property,Category.id_comp])),
    by
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change (z.val ≫ pullback.fst _ _) ≫ _ = _
      rw [Category.assoc,pullback.condition,← Category.assoc,z.property,Category.id_comp]
    ⟩
  left_inv x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact pullback.lift_fst ..
  right_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (pullback.lift_snd ..).trans z.property.symm

theorem finite_onto [IsFinite (raw a).hom.hom.left] [Surjective (raw a).hom.hom.left] :
    (∀ y : B.Points, Set.Finite {x : A.Points | pts a x = y}) ∧ Function.Surjective (pts a) := by
  have sec (y : B.Points) := finite_sections
    (pullback.snd (raw a).hom.hom.left (Additive.toMul y).left)
  constructor
  · intro y
    exact Set.finite_coe_iff.mp ((fibreEquiv a y).finite_iff.mpr (sec y).1)
  · intro y
    obtain ⟨x,hx⟩ := (fibreEquiv a y).symm (Classical.choice (sec y).2)
    exact ⟨x,hx⟩

theorem mult_of_scheme (A : AV K)
    (h : ∀ m : ℕ, 0 < m → IsFinite (raw (m • ident A)).hom.hom.left ∧
      Surjective (raw (m • ident A)).hom.hom.left) : Multiplication A := by
  constructor
  · intro m hm
    obtain ⟨fin,sur⟩ := h m hm
    simpa only [pts_nsmul,pts_ident] using (finite_onto (m • ident A)).1 0
  · intro m hm
    obtain ⟨fin,sur⟩ := h m hm
    intro y
    obtain ⟨x,hx⟩ := (finite_onto (m • ident A)).2 y
    exact ⟨x,by simpa only [pts_nsmul,pts_ident] using hx⟩

#print axioms mult_of_scheme
end AV

/-- Divisibility on all elements of the right annihilator is enough.
No congruence of x itself with a scalar is required. -/
theorem regular_by_division {S : Type} [Ring S] {r n d : ℕ}
    (b : Basis (Fin r) ℤ S) (hn : 0 < n) (hd : ¬ n ∣ d)
    (x : S) (div : ∀ z, x*z = 0 → ∃ y, d • z = n • y) :
    ∀ z, x*z = 0 → z = 0 := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let m := d % n
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have lt : m < n := Nat.mod_lt _ hn
  intro z
  induction z using (measure (Orders.ht b)).wf.induction with
  | h z ih =>
    intro hz
    by_contra nz
    obtain ⟨y,hy⟩ := div z hz
    let t := y - (d/n) • z
    have e : n • t = m • z := by
      dsimp only [t]
      rw [smul_sub,← hy,← mul_smul]
      exact sub_eq_iff_eq_add.mpr (by rw [← add_smul,Nat.mod_add_div])
    have small : Orders.ht b t < Orders.ht b z := by
      have pos := Orders.ht_pos b nz
      have mulht (a : ℕ) (v : S) : Orders.ht b (a • v) = a * Orders.ht b v := by
        simp only [Orders.ht,Finset.mul_sup₀,map_nsmul]
        simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
      have q := congrArg (Orders.ht b) e
      rw [mulht,mulht] at q
      exact Nat.lt_of_mul_lt_mul_left (q.trans_lt (Nat.mul_lt_mul_of_pos_right lt pos))
    have zero : x*t = 0 := Orders.unscale hn (by
      rw [← mul_smul_comm,e,mul_smul_comm,hz,smul_zero])
    exact nz (Orders.unscale hm (by rw [← e,ih t small zero,smul_zero]))

namespace AV
variable {K : Type} [Field K] {A B C : AV K} {n d : ℕ}

theorem comp_ident (a : A.Hom B) : comp a (ident A) = a :=
  raw_inj (Category.id_comp (raw a))
theorem ident_comp (a : A.Hom B) : comp (ident B) a = a :=
  raw_inj (Category.comp_id (raw a))

theorem nsmul_comp (m : ℕ) (a : B.Hom C) (b : A.Hom B) :
    comp (m • a) b = m • comp a b := by
  induction m with
  | zero => rw [zero_smul,zero_smul,zero_comp]
  | succ m ih => rw [succ_nsmul,succ_nsmul,add_comp,ih]

theorem comp_nsmul (m : ℕ) (a : B.Hom C) (b : A.Hom B) :
    comp a (m • b) = m • comp a b := by
  induction m with
  | zero => rw [zero_smul,zero_smul,comp_zero]
  | succ m ih => rw [succ_nsmul,succ_nsmul,comp_add,ih]

def exchange (u : A.Hom B) (v : B.Hom A) : (product A B).EndRing :=
  comp (i₂ A B) (comp u (π₁ A B)) + comp (i₁ A B) (comp v (π₂ A B))

theorem exchange_in (u : A.Hom B) (v : B.Hom A) :
    comp (exchange u v) (i₁ A B) = comp (i₂ A B) u := by
  rw [exchange,add_comp,reassociate,reassociate,left_left,comp_ident,
    reassociate,reassociate,right_left,comp_zero,comp_zero,add_zero]

theorem exchange_out (u : A.Hom B) (v : B.Hom A) :
    comp (π₂ A B) (exchange u v) = comp u (π₁ A B) := by
  rw [exchange,comp_add,← reassociate,right_right,ident_comp,
    ← reassociate,right_left,zero_comp,add_zero]

theorem exchange_eval (u : A.Hom B) (v : B.Hom A) (x : (product A B).Points) :
    pts (exchange u v) x =
      pair (pts v (pts (π₂ A B) x)) (pts u (pts (π₁ A B) x)) := by
  unfold exchange
  rw [show ∀ a b : (product A B).EndRing, pts (a+b) x = pts a x + pts b x from
    fun a b => map_add (evaluate x) a b]
  rw [pts_comp,pts_comp,pts_comp,pts_comp,pair,add_comm]

theorem kill_lift (f : A.torsion n →+ B.torsion n) (inj : Function.Injective f)
    (u : A.Hom B) (hu : ∀ t : A.torsion n, pts u t.val = d • (f t).val)
    (t : A.torsion n) (h : pts u t.val = 0) : d • t.val = 0 := by
  have eq : d • t = 0 := by
    apply inj
    rw [map_nsmul,map_zero]
    exact Subtype.ext ((hu t).symm.trans h)
  exact congrArg Subtype.val eq

theorem exchange_kill (f : A.torsion n ≃+ B.torsion n)
    (u : A.Hom B) (v : B.Hom A)
    (hu : ∀ t : A.torsion n, pts u t.val = d • (f t).val)
    (hv : ∀ t : B.torsion n, pts v t.val = d • (f.symm t).val)
    (t : (product A B).torsion n) (h : pts (exchange u v) t.val = 0) :
    d • t.val = 0 := by
  rw [exchange_eval] at h
  have zeros : pair (0 : A.Points) (0 : B.Points) = 0 := by simp [pair]
  obtain ⟨left,right⟩ := pair_inj.mp (h.trans zeros.symm)
  have a : d • pts (π₁ A B) t.val = 0 :=
    kill_lift f.toAddMonoidHom f.injective u hu (restrict n (π₁ A B) t) right
  have b : d • pts (π₂ A B) t.val = 0 :=
    kill_lift f.symm.toAddMonoidHom f.symm.injective v hv (restrict n (π₂ A B) t) left
  rw [← pair_proj t.val,pair,smul_add,← map_nsmul (pts (i₁ A B)),← map_nsmul (pts (i₂ A B)),a,b,map_zero,map_zero,add_zero]

#print axioms exchange_kill

end AV

namespace AV
variable {K : Type} [Field K] {A B : AV K} {n d r : ℕ}

/-- A two-sided inverse up to a positive scalar. -/
def Scaled (u : A.Hom B) : Prop :=
  ∃ (m : ℕ) (v : B.Hom A), 0 < m ∧ comp u v = m • ident B ∧ comp v u = m • ident A

theorem scaled_exchange (u : A.Hom B) (v : B.Hom A) (h : Scaled (exchange u v)) :
    Scaled u := by
  obtain ⟨m,w,hm,fw,bw⟩ := h
  refine ⟨m,comp (π₁ A B) (comp w (i₂ A B)),hm,?_,?_⟩
  · rw [← reassociate,← exchange_out,reassociate,← reassociate (exchange u v),fw,
      nsmul_comp,ident_comp,comp_nsmul,right_right]
  · rw [reassociate,reassociate,← exchange_in,← reassociate w,bw,
      nsmul_comp,ident_comp,comp_nsmul,left_left]

theorem scaled_of_kill (basis : Basis (Fin r) ℤ A.EndRing)
    (fac : Factors A A) (hn : 0 < n) (hd : ¬n ∣ d)
    (x : A.EndRing) (h : ∀ t : A.torsion n, pts x t.val = 0 → d • t.val = 0) :
    Scaled x := by
  apply scaled_inverse basis x
  apply regular_by_division basis hn hd
  intro z hz
  apply fac n hn
  intro t
  rw [pts_nsmul]
  apply h (restrict n z t)
  change pts x (pts z t.val) = 0
  rw [← pts_comp,show comp x z = 0 from hz,pts_zero_hom]

theorem scaled_of_torsion (basis : Basis (Fin r) ℤ (product A B).EndRing)
    (fac : Factors (product A B) (product A B)) (hn : 0 < n) (hd : ¬n ∣ d)
    (f : A.torsion n ≃+ B.torsion n)
    (u : A.Hom B) (v : B.Hom A)
    (hu : ∀ t : A.torsion n, pts u t.val = d • (f t).val)
    (hv : ∀ t : B.torsion n, pts v t.val = d • (f.symm t).val) :
    Scaled u :=
  scaled_exchange u v (scaled_of_kill basis fac hn hd _ (exchange_kill f u v hu hv))

def SchemeIsogeny (a : A.Hom B) : Prop :=
  IsFinite (raw a).hom.hom.left ∧ Surjective (raw a).hom.hom.left

def SchemeMult (A : AV K) : Prop := ∀ m : ℕ, 0 < m → SchemeIsogeny (m • ident A)

theorem Scaled.scheme {u : A.Hom B} (h : Scaled u) (a : SchemeMult A) (b : SchemeMult B) :
    SchemeIsogeny u := by
  obtain ⟨m,v,hm,fw,bw⟩ := h
  have hu := a m hm
  have hv := b m hm
  rw [← bw] at hu
  rw [← fw] at hv
  have : IsFinite ((raw u).hom.hom.left ≫ (raw v).hom.hom.left) := hu.1
  have : Surjective ((raw v).hom.hom.left ≫ (raw u).hom.hom.left) := hv.2
  have : IsSeparated ((raw v).hom.hom.left ≫ A.G.X.hom) := by
    rw [Over.w]
    infer_instance
  have := IsSeparated.of_comp (raw v).hom.hom.left A.G.X.hom
  exact ⟨IsFinite.of_comp _ (raw v).hom.hom.left, Surjective.of_comp (raw v).hom.hom.left _⟩

theorem SchemeIsogeny.isIsogeny {u : A.Hom B} (h : SchemeIsogeny u) : IsIsogeny u := by
  obtain ⟨fin,sur⟩ := h
  exact ⟨(finite_onto u).2,(finite_onto u).1 0⟩

#print axioms scaled_of_torsion
#print axioms Scaled.scheme

end AV

namespace AV

/-- Standard, qualitative inputs about multiplication, stable subgroups
and products. There is no assumption about torsion graphs or uniformity. -/
structure BasicGeometry : Prop where
  multiplication : ∀ (K : Type) [Field K] [NumberField K] (A : AV K), SchemeMult A
  quotient : ∀ (K : Type) [Field K] [NumberField K] (A : AV K), HasQuotients A
  dimension : ∀ (K : Type) [Field K] [NumberField K] (A B : AV K),
    (product A B).dim ≤ A.dim + B.dim
  factor : ∀ (K : Type) [Field K] [NumberField K] (A B : AV K), Factors A B

theorem BasicGeometry.law (h : BasicGeometry) : QuotientLaw := by
  intro K _ _ A B
  have m := mult_of_scheme A (h.multiplication K A)
  exact ⟨m,h.factor K A B,fun _ hn f hf =>
    extend_graph m hn f hf (h.quotient K _) (h.dimension K)⟩

/-- Every lift of D times the bijection is a finite surjective scheme
morphism, including when D shares a nontrivial factor with n. -/
def SchemeTateAt {K : Type} [Field K] (D n : ℕ) (A B : AV K) : Prop :=
  TateAt D n A B ∧
  ∀ f : A.torsion n →+ B.torsion n, Equivariant f → Function.Bijective f →
    ¬n ∣ D → ∀ u : A.Hom B, restrict n u = D • f → SchemeIsogeny u

theorem strong_tate (input : Count) (h : BasicGeometry) {g d : ℕ} {P : Budget}
    (cov : Covers (3*g) d P) (K : Type) [Field K] [NumberField K] (degree : finrank ℚ K ≤ d)
    (A B : AV K) (ha : A.dim ≤ g) (hb : B.dim ≤ g) (n : ℕ) (hn : 0 < n) :
    SchemeTateAt P.D n A B := by
  have hprod := h.dimension K A B
  obtain ⟨r,⟨basis⟩⟩ := cov.basis degree (A := product A B) (by omega)
  have strong : ∀ f : A.torsion n →+ B.torsion n, Equivariant f → Function.Bijective f →
      ¬n ∣ P.D → ∀ u : A.Hom B, restrict n u = P.D • f → SchemeIsogeny u := by
    intro f hf bij hd u eq
    let e := AddEquiv.ofBijective f bij
    obtain ⟨v,hv⟩ := graph_tate input (cov.graph h.law degree hb ha hn _ (inverse_equivariant e hf))
    have hu (x : A.torsion n) : pts u x.val = P.D • (e x).val := by
      have hx := DFunLike.congr_fun eq x
      rw [AddMonoidHom.smul_apply] at hx
      exact congrArg Subtype.val hx
    have scaled := scaled_of_torsion basis (h.factor K _ _) hn hd e u v hu hv
    exact scaled.scheme (h.multiplication K _) (h.multiplication K _)
  refine ⟨⟨?_,?_⟩,strong⟩
  · intro u
    constructor
    · intro hu
      exact h.factor K A B n hn u fun x => congrArg (fun f : A.torsion n →+ B.torsion n =>
        (f x).val) hu
    · rintro ⟨v,rfl⟩
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      change pts (n • v) x.val = 0
      rw [pts_nsmul,← map_nsmul,show n • x.val = 0 from x.property,map_zero]
  · intro f hf
    obtain ⟨u,hu⟩ := graph_tate input (cov.graph h.law degree ha hb hn f hf)
    have eq : restrict n u = P.D • f := by
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.smul_apply]
      exact Subtype.ext (hu x)
    exact ⟨⟨u,eq⟩,fun cop => coprime_lift cop _ hu, fun hd bij =>
      ⟨u,(strong f hf bij hd u eq).isIsogeny⟩⟩

#print axioms BasicGeometry.law
#print axioms strong_tate

end AV

namespace Local
open AV

theorem scheme_tate (input : Count) (h : BasicGeometry) {g d : ℕ} (data : Family (3*g) d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B := by
  obtain ⟨P,cov⟩ := data.covers
  exact ⟨P.D,P.pos,strong_tate input h cov⟩

theorem geometric (input : Count) (h : FieldData) {g d : ℕ}
    (data : Family g (enlargedDegree g d)) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A : AV K, A.dim ≤ g → represented t A.geometric.EndRing :=
  AV.geometric_coleman input h.descent data.covers

#print axioms scheme_tate
#print axioms geometric
end Local
end Coleman
end
