import frey_mazur.formal.Shadow
import Mathlib.AlgebraicGeometry.ValuativeCriterion

set_option autoImplicit false
noncomputable section
namespace Coleman.Reindex
open CategoryTheory AlgebraicGeometry Filter
variable {I F : Type} [Field F]

def change (F : Type) [Field F] (n : I → I) : (I → F) →+* (I → F) where
  toFun a := a ∘ n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def eval (F : Type) [Field F] (i : I) : (I → F) →+* F where
  toFun a := a i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev point (F : Type) [Field F] (i : I) : Spec (.of F) ⟶ Spec (.of (I → F)) := Spec.map (CommRingCat.ofHom (eval F i))
abbrev restrict (F : Type) [Field F] (n : I → I) : Spec (.of (I → F)) ⟶ Spec (.of (I → F)) := Spec.map (CommRingCat.ofHom (change F n))

theorem eval_change (i : I) (n : I → I) : point F i ≫ restrict F n = point F (n i) := by
  rw [point,restrict,← Spec.map_comp]
  rfl

variable (U : Ultrafilter I)

abbrev K (U : Ultrafilter I) (F : Type) [Field F] := Germ (U : Filter I) F
abbrev η (U : Ultrafilter I) (F : Type) [Field F] : Spec (.of (K U F)) ⟶ Spec (.of (I → F)) :=
  Spec.map (CommRingCat.ofHom (Germ.coeRingHom (R := F) (U : Filter I)))

theorem ultrachange (n : I → I) (h : ∀ᶠ i in (U : Filter I), n i = i) :
    η U F ≫ restrict F n = η U F := by
  rw [η,restrict,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact Germ.coe_eq.mpr (h.mono fun i hi => congrArg a hi)

/-- Replace a family off an ultrafilter-large set so that its whole
spectrum lands in a prescribed open neighborhood of the ultrafilter point. -/
theorem stay (W : Set (PrimeSpectrum (I → F))) (op : IsOpen W)
    (h : η U F (IsLocalRing.closedPoint (K U F)) ∈ W) :
    ∃ n : I → I, (∀ᶠ i in (U : Filter I), n i = i) ∧ Set.range (restrict F n) ⊆ W := by
  classical
  obtain ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,hm,hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h op
  have nz : ∀ᶠ i in (U : Filter I), s i ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    intro e
    have h0 : (s : K U F) = 0 := Germ.coe_eq.mpr e
    apply (PrimeSpectrum.mem_basicOpen s _).mp hm
    change (s : K U F) ∈ (IsLocalRing.closedPoint (K U F)).asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  obtain ⟨j,hj⟩ := nz.exists
  let n (i : I) := if s i ≠ 0 then i else j
  refine ⟨n,nz.mono fun i hi => ite_eq_left hi,?_⟩
  have hu : IsUnit (change F n s) := by
    apply Pi.isUnit_iff.mpr
    intro i
    change IsUnit (s (if s i ≠ 0 then i else j))
    split
    · exact isUnit_iff_ne_zero.mpr (by assumption)
    exact isUnit_iff_ne_zero.mpr hj
  rintro _ ⟨x,rfl⟩
  apply hs
  apply (PrimeSpectrum.mem_basicOpen s _).mpr
  have : x.asIdeal.IsPrime := x.isPrime
  exact Ideal.notMem_of_isUnit x.asIdeal hu

#print axioms stay
#print axioms ultrachange

variable {X V : Scheme.{0}}

/-- An affine family whose ultrafilter point factors through an open
immersion can be replaced by a family in that open, retaining the
ultrafilter point and almost all individual points. -/
theorem move (g : Spec (.of (I → F)) ⟶ X) (v : V ⟶ X) [IsOpenImmersion v]
    (z : Spec (.of (K U F)) ⟶ V) (hz : z ≫ v = η U F ≫ g) :
    ∃ a : Spec (.of (I → F)) ⟶ V, η U F ≫ a = z ∧
      ∀ᶠ i in (U : Filter I), point F i ≫ a ≫ v = point F i ≫ g := by
  have e : η U F (IsLocalRing.closedPoint (K U F)) ∈ g ⁻¹' Set.range v := by
    refine ⟨z (IsLocalRing.closedPoint (K U F)),?_⟩
    exact congrArg (fun a : Spec (.of (K U F)) ⟶ X => a (IsLocalRing.closedPoint (K U F))) hz
  obtain ⟨n,hn,sub⟩ := stay U _ ((IsOpenImmersion.isOpen_range v).preimage g.continuous) e
  have h : Set.range (restrict F n ≫ g) ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    exact sub ⟨x,rfl⟩
  refine ⟨IsOpenImmersion.lift v _ h,?_,?_⟩
  · rw [← cancel_mono v,Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc,
      ultrachange U _ hn,hz]
  filter_upwards [hn] with i hi
  rw [IsOpenImmersion.lift_fac,← Category.assoc,eval_change,hi]

#print axioms move

theorem index {P : I → Prop} (h : ∀ᶠ i in (U : Filter I), P i) :
    ∃ n : I → I, (∀ i, P (n i)) ∧ ∀ᶠ i in (U : Filter I), n i = i := by
  classical
  obtain ⟨j,hj⟩ := h.exists
  refine ⟨fun i => if P i then i else j,?_,h.mono fun i hi => ite_eq_left hi⟩
  intro i
  dsimp only
  split
  · assumption
  exact hj

theorem assemble {R : CommRingCat} (x : I → (Spec (.of F) ⟶ Spec R)) :
    ∃ g : Spec (.of (I → F)) ⟶ Spec R, ∀ i, point F i ≫ g = x i := by
  let a := RingHom.pi (fun i => (Spec.preimage (x i)).hom)
  refine ⟨Spec.map (CommRingCat.ofHom a),?_⟩
  intro i
  rw [point,← Spec.map_comp]
  exact Spec.map_preimage (x i)

theorem family [CompactSpace X] (p : I → (Spec (.of F) ⟶ X)) :
    ∃ g : Spec (.of (I → F)) ⟶ X, ∀ᶠ i in (U : Filter I), point F i ≫ g = p i := by
  let b (i : I) := p i (IsLocalRing.closedPoint F)
  obtain ⟨x,_,hx⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds' (U.map b) (show Set.univ ∈ (U.map b : Filter X) from univ_mem)
  obtain ⟨R,v,hv,mem,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  have e : ∀ᶠ i in (U : Filter I), b i ∈ Set.range v :=
    hx ((IsOpenImmersion.isOpen_range v).mem_nhds mem)
  obtain ⟨n,hn,h⟩ := index U e
  have w (i) : Set.range (p (n i)) ⊆ Set.range v := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint F)]
    exact hn i
  obtain ⟨g,hg⟩ := assemble fun i => IsOpenImmersion.lift v _ (w i)
  refine ⟨g ≫ v,?_⟩
  filter_upwards [h] with i hi
  rw [← Category.assoc,hg,IsOpenImmersion.lift_fac,hi]

#print axioms family
end Coleman.Reindex
end
