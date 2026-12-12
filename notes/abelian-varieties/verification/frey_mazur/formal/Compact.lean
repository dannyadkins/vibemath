import frey_mazur.formal.Reindex


set_option autoImplicit false
noncomputable section
namespace Coleman.Specialize
open CategoryTheory AlgebraicGeometry Filter Reindex
variable {I F : Type} (U : Ultrafilter I) [NormedField F] [ProperSpace F]
    {X : Scheme.{0}} {R : CommRingCat.{0}}

abbrev O (U : Ultrafilter I) (F : Type) [NormedField F] [ProperSpace F] := ↥(Shadow.ring U F)
abbrev inc (U : Ultrafilter I) (F : Type) [NormedField F] [ProperSpace F] :
    Spec (.of (K U F)) ⟶ Spec (.of (O U F)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (O U F) (K U F)))
abbrev base (U : Ultrafilter I) (F : Type) [NormedField F] [ProperSpace F] :
    Spec (.of (O U F)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (Shadow.diagonal U F))
abbrev red (U : Ultrafilter I) (F : Type) [NormedField F] [ProperSpace F] :
    Spec (.of F) ⟶ Spec (.of (O U F)) :=
  Spec.map (CommRingCat.ofHom (Shadow.standard U F))

theorem red_base : red U F ≫ base U F = 𝟙 _ := by
  rw [red,base,← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((Shadow.standard U F).comp (Shadow.diagonal U F))) = _
  rw [Shadow.retraction]
  exact Spec.map_id _

theorem constant (q : Spec (.of (I → F)) ⟶ Spec R) (c : Spec (.of F) ⟶ Spec R)
    (h : ∀ᶠ i in (U : Filter I), point F i ≫ q = c) :
    η U F ≫ q = inc U F ≫ base U F ≫ c := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective q
  obtain ⟨b,rfl⟩ := Spec.map_surjective c
  rw [η,inc,base,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  change ((a.hom r : I → F) : K U F) = (fun _ : I => b.hom r : K U F)
  apply Germ.coe_eq.mpr
  filter_upwards [h] with i hi
  rw [point,← Spec.map_comp] at hi
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hi)) r

/-- Specialize a family through a valuation ring by universal closedness. -/
theorem extend (f : X ⟶ Spec R) [UniversallyClosed f] (c : Spec (.of F) ⟶ Spec R)
    (g : Spec (.of (I → F)) ⟶ X) (e : ∀ᶠ i in (U : Filter I), point F i ≫ g ≫ f = c) :
    ∃ z : Spec (.of (O U F)) ⟶ X, inc U F ≫ z = η U F ≫ g ∧ red U F ≫ z ≫ f = c := by
  have h : ValuativeCriterion.Existence f := by
    have a : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at a
    exact a.1
  have w : (η U F ≫ g) ≫ f = inc U F ≫ base U F ≫ c := by
    rw [Category.assoc]
    exact constant U (g ≫ f) c e
  let S : ValuativeCommSq f :=
    { R := O U F
      K := K U F
      i₁ := η U F ≫ g
      i₂ := base U F ≫ c
      commSq := ⟨w⟩ }
  obtain ⟨z,h₁,h₂⟩ := (h S).exists_lift
  refine ⟨z,h₁,?_⟩
  change z ≫ f = base U F ≫ c at h₂
  rw [h₂,← Category.assoc,red_base,Category.id_comp]

#print axioms red_base
#print axioms extend

theorem local_factor (z : Spec (.of (O U F)) ⟶ X) :
    ∃ (A : CommRingCat) (v : Spec A ⟶ X), IsOpenImmersion v ∧
      ∃ b : Spec (.of (O U F)) ⟶ Spec A, b ≫ v = z := by
  let x := IsLocalRing.closedPoint (O U F)
  obtain ⟨A,v,hv,mem,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show z x ∈ (⊤ : X.Opens) from trivial)
  have h : Set.range z ⊆ Set.range v := by
    rintro _ ⟨t,rfl⟩
    have e := (IsLocalRing.specializes_closedPoint t).map z.continuous
    exact e.mem_open (IsOpenImmersion.isOpen_range v) mem
  exact ⟨A,v,hv,_,IsOpenImmersion.lift_fac _ _ h⟩

open Topology

theorem coord (a : Spec (.of (I → F)) ⟶ Spec R) (b : Spec (.of (O U F)) ⟶ Spec R)
    (h : η U F ≫ a = inc U F ≫ b) (r : R) :
    Tendsto (fun i => (Spec.preimage (point F i ≫ a)).hom r)
      (U : Filter I) (𝓝 ((Spec.preimage (red U F ≫ b)).hom r)) := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective a
  obtain ⟨g,rfl⟩ := Spec.map_surjective b
  rw [η,inc,← Spec.map_comp,← Spec.map_comp] at h
  have e : Shadow.germ U F (f.hom r) = (g.hom r).val :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r
  simp only [point,red,← Spec.map_comp,Spec.preimage_map]
  exact Shadow.limit U F (g.hom r) (f.hom r) e

#print axioms local_factor
#print axioms coord
end Coleman.Specialize
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Strong
open CategoryTheory AlgebraicGeometry Filter Topology
variable {F : Type} [NormedField F] {X Y : Scheme.{0}}
    {S D : Type} [TopologicalSpace S] [TopologicalSpace D] {R : CommRingCat.{0}}

def atValue (F : Type) [NormedField F] (s : S) : C(S,F) →+* F where
  toFun f := f s
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev pt (F : Type) [NormedField F] (s : S) : Spec (.of F) ⟶ Spec (.of C(S,F)) :=
  Spec.map (CommRingCat.ofHom (atValue F s))

abbrev Points (F : Type) [NormedField F] (X : Scheme.{0}) := (Spec (.of F) ⟶ X)

def family (a : Spec (.of C(S,F)) ⟶ X) (s : S) : Points F X := pt F s ≫ a

/-- The topology tested by families over rings of continuous functions. -/
@[instance_reducible] def space (F : Type) [NormedField F] (X : Scheme.{0}) : TopologicalSpace (Points F X) where
  IsOpen W := ∀ (S : Type) [TopologicalSpace S] (a : Spec (.of C(S,F)) ⟶ X),
    IsOpen (family a ⁻¹' W)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter W Z h k := fun S _ a => (h S a).inter (k S a)
  isOpen_sUnion T h := by
    intro S _ a
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun W hw => h W hw S a

attribute [local instance] space

theorem test (a : Spec (.of C(S,F)) ⟶ X) : Continuous (family a) :=
  continuous_def.mpr fun _ h => h S a

def push (F : Type) [NormedField F] (v : X ⟶ Y) (p : Points F X) : Points F Y := p ≫ v

theorem morphism (v : X ⟶ Y) : Continuous (push F v) := by
  apply continuous_def.mpr
  intro W h S _ a
  have hh : push F v ∘ family a = family (a ≫ v) := funext fun s => Category.assoc _ _ _
  rw [← Set.preimage_comp,hh]
  exact h S _

def value (F : Type) [NormedField F] (r : R) (p : Points F (Spec R)) : F :=
  (Spec.preimage p).hom r

theorem coordinate (r : R) : Continuous (value F r) := by
  apply continuous_def.mpr
  intro W h S _ a
  obtain ⟨f,rfl⟩ := Spec.map_surjective a
  have eq : value F r ∘ family (Spec.map f) = ⇑(f.hom r) := by
    funext s
    simp only [Function.comp_apply,value,family,pt,← Spec.map_comp,Spec.preimage_map]
    rfl
  rw [← Set.preimage_comp,eq]
  exact h.preimage (f.hom r).continuous

def collect (p : S → Points F (Spec R)) (h : ∀ r, Continuous (value F r ∘ p)) :
    R →+* C(S,F) where
  toFun r := ⟨_,h r⟩
  map_zero' := by ext s; exact map_zero (Spec.preimage (p s)).hom
  map_one' := by ext s; exact map_one (Spec.preimage (p s)).hom
  map_add' x y := by ext s; exact map_add (Spec.preimage (p s)).hom x y
  map_mul' x y := by ext s; exact map_mul (Spec.preimage (p s)).hom x y

theorem assemble (p : S → Points F (Spec R)) (h : ∀ r, Continuous (value F r ∘ p)) :
    ∃ a : Spec (.of C(S,F)) ⟶ Spec R, family a = p := by
  refine ⟨Spec.map (CommRingCat.ofHom (collect p h)),?_⟩
  funext s
  rw [family,pt,← Spec.map_comp]
  exact Spec.map_preimage (p s)

theorem continuous_affine (p : S → Points F (Spec R)) :
    Continuous p ↔ ∀ r, Continuous (value F r ∘ p) := by
  refine ⟨fun h r => (coordinate r).comp h,fun h => ?_⟩
  obtain ⟨a,rfl⟩ := assemble p h
  exact test a

theorem limit_affine {I : Type} {l : Filter I} (p : I → Points F (Spec R))
    (x : Points F (Spec R)) (h : ∀ r, Tendsto (value F r ∘ p) l (𝓝 (value F r x))) :
    Tendsto p l (𝓝 x) := by
  let a : Points F (Spec R) → (R → F) := fun q r => value F r q
  let u := TopologicalSpace.induced a inferInstance
  have h₁ : @Tendsto _ _ p l (@nhds _ u x) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_pi_nhds.mpr h
  have h₂ : @Continuous _ _ u (space F (Spec R)) id := by
    let := u
    apply (continuous_affine (S := Points F (Spec R)) id).mpr
    exact fun r => (continuous_apply r).comp (continuous_induced_dom (f := a))
  have t : Tendsto (@id (Points F (Spec R))) (@nhds _ u x) (@nhds _ (space F (Spec R)) x) :=
    @Continuous.tendsto _ _ u (space F (Spec R)) id h₂ x
  exact t.comp h₁

#print axioms morphism
#print axioms continuous_affine
#print axioms limit_affine

def pre (F : Type) [NormedField F] (j : C(D,S)) : C(S,F) →+* C(D,F) where
  toFun f := f.comp j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev change (F : Type) [NormedField F] (j : C(D,S)) : Spec (.of C(D,F)) ⟶ Spec (.of C(S,F)) :=
  Spec.map (CommRingCat.ofHom (pre F j))

theorem restrict (j : C(D,S)) (s : D) : pt F s ≫ change F j = pt F (j s) := by
  rw [pt,change,← Spec.map_comp]
  rfl

theorem unit {g : C(S,F)} (h : ∀ s, g s ≠ 0) : IsUnit g := by
  let i : C(S,F) := ⟨fun s => (g s)⁻¹,g.continuous.inv₀ h⟩
  refine isUnit_iff_exists_inv.mpr ⟨i,?_⟩
  ext s
  exact mul_inv_cancel₀ (h s)

def inclusion (W : Set S) : C(W,S) := ⟨Subtype.val,continuous_subtype_val⟩

theorem neighborhood (W : Set (PrimeSpectrum C(S,F))) (op : IsOpen W)
    {s : S} (h : pt F s (IsLocalRing.closedPoint F) ∈ W) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ Set.range (change F (inclusion V)) ⊆ W := by
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,hm,hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h op
  let V := {t | a t ≠ 0}
  refine ⟨V,isOpen_ne_fun a.continuous continuous_const,?_,?_⟩
  · intro eq
    apply (PrimeSpectrum.mem_basicOpen a _).mp hm
    change a s ∈ (IsLocalRing.closedPoint F).asIdeal
    rw [eq]
    exact Ideal.zero_mem _
  rintro _ ⟨x,rfl⟩
  apply hs
  apply (PrimeSpectrum.mem_basicOpen a _).mpr
  have : x.asIdeal.IsPrime := x.isPrime
  exact Ideal.notMem_of_isUnit x.asIdeal (unit (g := pre F (inclusion V) a) fun t => t.property)

theorem open_map (v : X ⟶ Y) [IsOpenImmersion v] : IsOpenMap (push F v) := by
  intro W hw S _ a
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨x,hx,eq⟩ := hs
  have b : pt F s (IsLocalRing.closedPoint F) ∈ a ⁻¹' Set.range v := by
    refine ⟨x (IsLocalRing.closedPoint F),?_⟩
    exact congrArg (fun q : Points F Y => q (IsLocalRing.closedPoint F)) eq
  obtain ⟨V,op,mem,h⟩ := neighborhood _ ((IsOpenImmersion.isOpen_range v).preimage a.continuous) b
  let j := inclusion V
  have z : Set.range (change F j ≫ a) ⊆ Set.range v := by
    rintro _ ⟨t,rfl⟩
    exact h ⟨t,rfl⟩
  let l := IsOpenImmersion.lift v _ z
  have e (t : V) : family l t ≫ v = family a t.val := by
    rw [family,Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc,restrict]
    rfl
  have u : IsOpen ((↑) '' (family l ⁻¹' W) : Set S) :=
    op.isOpenMap_subtype_val _ (hw V l)
  have r : family l ⟨s,mem⟩ = x := (cancel_mono v).mp ((e _).trans eq.symm)
  refine mem_of_superset (u.mem_nhds ⟨⟨s,mem⟩,show family l ⟨s,mem⟩ ∈ W by rw [r];exact hx,rfl⟩) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,ht,e t⟩

theorem embedding (v : X ⟶ Y) [IsOpenImmersion v] : IsOpenEmbedding (push F v) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (morphism v)
    (fun _ _ e => (cancel_mono v).mp e) (open_map v)

#print axioms embedding
end Coleman.Strong
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Plots
open CategoryTheory AlgebraicGeometry Filter Topology Strong
attribute [local instance] Strong.space
variable {F : Type} [NormedField F] {X Y : Scheme.{0}}
    {S D : Type} [TopologicalSpace S] [TopologicalSpace D] {R : CommRingCat.{0}}

theorem chart (p : Points F X) : ∃ (A : CommRingCat) (v : Spec A ⟶ X),
    IsOpenImmersion v ∧ p ∈ Set.range (push F v) := by
  obtain ⟨A,v,hv,h,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show p (IsLocalRing.closedPoint F) ∈ (⊤ : X.Opens) from trivial)
  have w : Set.range p ⊆ Set.range v := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint F)]
    exact h
  exact ⟨A,v,hv,_,IsOpenImmersion.lift_fac _ _ w⟩

theorem local_family (p : S → Points F X) (hp : Continuous p) (s : S) :
    ∃ W : Set S, IsOpen W ∧ s ∈ W ∧
      ∃ a : Spec (.of C(W,F)) ⟶ X, ∀ t : W, family a t = p t := by
  obtain ⟨A,v,hv,h⟩ := chart (p s)
  let W := p ⁻¹' Set.range (push F v)
  have r (t : W) : ∃ q : Points F (Spec A), push F v q = p t := t.property
  choose q e using r
  have g : Continuous q := (embedding v).isInducing.continuous_iff.mpr (by
    rw [show push F v ∘ q = p ∘ Subtype.val from funext e]
    exact hp.comp continuous_subtype_val)
  obtain ⟨a,ha⟩ := assemble q ((continuous_affine q).mp g)
  refine ⟨W,(embedding v).isOpen_range.preimage hp,h,a ≫ v,?_⟩
  intro t
  rw [family,← Category.assoc]
  exact (congrArg (push F v) (congrFun ha t)).trans (e t)

/-- Two maps to an affine scheme agree if they agree on all the
evaluation points of the continuous function ring. -/
theorem ext (a b : Spec (.of C(S,F)) ⟶ Spec R) (h : ∀ s, family a s = family b s) : a = b := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective a
  obtain ⟨b,rfl⟩ := Spec.map_surjective b
  congr 1
  apply CommRingCat.hom_ext
  ext r s
  specialize h s
  rw [family,family,pt,← Spec.map_comp,← Spec.map_comp] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

#print axioms local_family
#print axioms ext

theorem continuous_of_local (p : S → Points F X)
    (h : ∀ s, ∃ W : Set S, IsOpen W ∧ s ∈ W ∧
      ∃ a : Spec (.of C(W,F)) ⟶ X, ∀ t : W, family a t = p t) :
    Continuous p := by
  apply continuous_def.mpr
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  obtain ⟨W,op,hW,a,ha⟩ := h s
  have u : IsOpen ((↑) '' (family a ⁻¹' V) : Set S) :=
    op.isOpenMap_subtype_val _ (hv W a)
  have v : family a ⟨s,hW⟩ ∈ V := by rw [ha];exact hs
  refine mem_of_superset (u.mem_nhds ⟨⟨s,hW⟩,v,rfl⟩) ?_
  rintro _ ⟨t,ht,rfl⟩
  change p t ∈ V
  rw [← ha]
  exact ht

theorem both (p : S → Points F X) (q : S → Points F Y)
    (hp : Continuous p) (hq : Continuous q) (s : S) :
    ∃ W : Set S, IsOpen W ∧ s ∈ W ∧
    ∃ (a : Spec (.of C(W,F)) ⟶ X) (b : Spec (.of C(W,F)) ⟶ Y),
      (∀ t : W, family a t = p t) ∧ (∀ t : W, family b t = q t) := by
  obtain ⟨U,oU,u,a,e⟩ := local_family p hp s
  obtain ⟨V,oV,v,b,d⟩ := local_family q hq s
  let i : C(↥(U ∩ V),U) := ⟨fun t => ⟨t,t.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let j : C(↥(U ∩ V),V) := ⟨fun t => ⟨t,t.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨U ∩ V,oU.inter oV,⟨u,v⟩,change F i ≫ a,change F j ≫ b,?_,?_⟩
  · intro t
    rw [family,← Category.assoc,restrict]
    exact e (i t)
  · intro t
    rw [family,← Category.assoc,restrict]
    exact d (j t)

#print axioms continuous_of_local
#print axioms both
end Coleman.Plots
end
set_option autoImplicit false
noncomputable section
namespace Coleman.Compact
open CategoryTheory AlgebraicGeometry Filter Topology Reindex Specialize Strong
attribute [local instance] Strong.space

variable {I F : Type} (U : Ultrafilter I) [NormedField F] [ProperSpace F]
    {X : Scheme.{0}} {R : CommRingCat.{0}}

/-- A valuative extension determines a limit in the strong topology. -/
theorem limit (g : Spec (.of (I → F)) ⟶ X) (z : Spec (.of (O U F)) ⟶ X)
    (h : inc U F ≫ z = η U F ≫ g) :
    Tendsto (fun i => point F i ≫ g) (U : Filter I) (𝓝 (red U F ≫ z)) := by
  obtain ⟨A,v,hv,b,rfl⟩ := local_factor U z
  rw [← Category.assoc] at h
  obtain ⟨a,ha,agree⟩ := move U g v (inc U F ≫ b) h
  have h₁ : Tendsto (fun i => point F i ≫ a) (U : Filter I) (𝓝 (red U F ≫ b)) :=
    limit_affine _ _ (fun r => coord U a b ha r)
  rw [← Category.assoc]
  refine (((morphism (F := F) v).tendsto _).comp h₁).congr' ?_
  filter_upwards [agree] with i hi
  change (point F i ≫ a) ≫ v = point F i ≫ g
  rwa [Category.assoc]

theorem proper [CompactSpace X] (f : X ⟶ Spec R) [UniversallyClosed f]
    (c : Spec (.of F) ⟶ Spec R) :
    IsCompact {x : Points F X | x ≫ f = c} := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro V hV
  obtain ⟨g,hg⟩ := Reindex.family V (fun x => x)
  have e : ∀ᶠ i in (V : Filter (Points F X)), point F i ≫ g ≫ f = c := by
    filter_upwards [hg,hV] with i hi e
    rw [← Category.assoc,hi]
    exact e
  obtain ⟨z,hw,hz⟩ := extend V f c g e
  refine ⟨red V F ≫ z,by change (_ ≫ _) ≫ _ = _;rwa [Category.assoc],?_⟩
  exact (limit V g z hw).congr' hg

#print axioms limit
#print axioms proper
end Coleman.Compact
end
