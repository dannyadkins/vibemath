import frey_mazur.formal.Poincare

set_option autoImplicit false
noncomputable section
namespace Coleman.GeoFactor
open CategoryTheory AlgebraicGeometry MonObj GrpObj AV AV.Change AV.Power
variable {K : Type} [Field K] {A B C : AV K} {d : ℕ}
local notation "Ω" => AlgebraicClosure K

variable (K) in
def link : base (AlgebraicClosure K) ≅
    src K (AlgebraicClosure K) := by
  let i := CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))
  have hi : IsIso i := (ConcreteCategory.isIso_iff_bijective i).mpr
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have e : IsIso (base Ω).hom := inferInstanceAs (IsIso (Spec.map i))
  exact Over.isoMk (asIso (base Ω).hom) (by rw [src_id,Category.comp_id];rfl)

def send (A : AV K) : A.Points →+ A.geometric.Points where
  toFun x := Additive.ofMul ((link K).hom ≫ up Ω x)
  map_zero' := by
    have h := up_add Ω (0 : A.Points) 0
    rw [zero_add] at h
    have eq : up Ω (0 : A.Points) = 1 :=
      mul_left_cancel (h.symm.trans (_root_.mul_one _).symm)
    rw [eq]
    exact congrArg Additive.ofMul (MonObj.comp_one (link K).hom)
  map_add' x y := by
    rw [up_add]
    exact congrArg Additive.ofMul (MonObj.comp_mul _ _ _)

theorem bij (A : AV K) : Function.Bijective (send A) := by
  constructor
  · intro x y h
    have eq : up Ω x = up Ω y :=
      (cancel_epi (link K).hom).mp (congrArg Additive.toMul h)
    simpa only [down_up] using congrArg (down Ω) eq
  intro z
  refine ⟨down Ω ((link K).inv ≫ Additive.toMul z),?_⟩
  apply Additive.toMul.injective
  change (link K).hom ≫ up Ω (down Ω ((link K).inv ≫ Additive.toMul z)) = _
  rw [up_down,Iso.hom_inv_id_assoc]
  rfl

theorem eval (f : A.geometric.Hom B.geometric) (x : A.Points) :
    pts f (send A x) = send B (ev f x) := by
  apply Additive.toMul.injective
  change ((link K).hom ≫ up Ω x) ≫ (raw f).hom.hom =
    (link K).hom ≫ up Ω (down Ω (up Ω x ≫ (raw f).hom.hom))
  rw [up_down]
  exact Category.assoc (link K).hom (up Ω x) (raw f).hom.hom

set_option backward.isDefEq.respectTransparency false in
theorem cover {q : A.Hom B} (h : Cover q) : Cover (geometric_map q) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have hp := base_change_square (A := A) (B := B) j (raw q).hom.hom
  exact ⟨⟨MorphismProperty.of_isPullback hp h.1.1,MorphismProperty.of_isPullback hp h.1.2⟩,
    MorphismProperty.of_isPullback hp h.2.1,MorphismProperty.of_isPullback hp h.2.2⟩

variable [CharZero K]

theorem factor {q : A.Hom B} (h : Cover q) (hd : 0 < d) (f : A.Hom C)
    (k : ∀ x, d • pts q x = 0 → pts f x = 0) :
    ∃ g : B.Hom C, ∀ x, pts g (d • pts q x) = pts f x := by
  obtain ⟨v,hv⟩ := h.factor f (fun x hx => k _ (by rw [hx,smul_zero]))
  have eq (x) : pts v (pts q x) = pts f x := by rw [← pts_comp,hv]
  obtain ⟨g,hg⟩ := (mult_cover B d hd).factor v (by
    intro y hy
    obtain ⟨x,rfl⟩ := h.1.isIsogeny.1 y
    rw [eq]
    rw [pts_nsmul,pts_ident] at hy
    exact k x hy)
  refine ⟨g,fun x => ?_⟩
  have e := congrArg (fun l => pts l (pts q x)) hg
  simpa only [pts_comp,pts_nsmul,pts_ident,eq] using e

theorem geometric {q : A.Hom B} (h : Cover q) (hd : 0 < d)
    (f : A.geometric.Hom C.geometric) (k : ∀ x, d • pts q x = 0 → ev f x = 0) :
    ∃ g : B.geometric.Hom C.geometric, ∀ x, ev g (d • pts q x) = ev f x := by
  obtain ⟨g,hg⟩ := factor (cover h) hd f (by
    intro z hz
    obtain ⟨x,rfl⟩ := (bij A).2 z
    rw [eval,ev_ground,← map_nsmul,map_eq_zero_iff _ (bij B).1] at hz
    rw [eval,k x hz,map_zero])
  refine ⟨g,fun x => (bij C).1 ?_⟩
  have e := hg (send A x)
  rw [eval,ev_ground,← map_nsmul,eval,eval] at e
  exact e

#print axioms bij
#print axioms eval
#print axioms cover
#print axioms factor
#print axioms geometric
end Coleman.GeoFactor
end
