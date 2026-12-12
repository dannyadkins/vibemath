import frey_mazur.formal.Orbit
import frey_mazur.formal.Embedded

set_option autoImplicit false
noncomputable section
namespace Coleman.GroundHull
open CategoryTheory MonoidalCategory MonObj GrpObj AlgebraicGeometry TopologicalSpace AV AV.Power AV.Change Rational
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K}
local notation "Ω" => AlgebraicClosure K

theorem realize [IsAlgClosed K] {H : Type} [AddCommGroup H]
    (f : H →+ Additive (Pt B.G.X)) (e : base K ≅ 𝟙_ (Over (Spec (.of K))))
    (irr : IsIrreducible (Orbit.closed f : Set B.G.X.left))
    (g : ℕ) (h : topologicalKrullDim (ClosedSet.locus (Orbit.closed f)) ≤ (g : WithBot ℕ∞)) :
    ∃ (Y : AV K) (i : Y.Hom B), Y.dim ≤ g ∧ Function.Injective (pts i) ∧
      ∀ x, ∃ y, pts i y = Additive.ofMul (e.hom ≫ Additive.toMul (f x)) := by
  have u : loc η[B.G.X] ∈ Orbit.closed f := by
    have u := Orbit.mem f 0
    rw [Orbit.place,map_zero] at u
    rw [MonObj.one_eq_one]
    exact u
  obtain ⟨Y,i,dim,inj,pt⟩ := Embedded.build (A := B) (Orbit.closed f) irr u
    (fun _ => Orbit.inverse f) (fun _ _ => Orbit.product f)
  refine ⟨Y,i,?_,inj,?_⟩
  · rw [dim] at h
    exact_mod_cast h
  intro x
  obtain ⟨b,hb⟩ := pt (Additive.toMul (f x)) (Orbit.mem f x)
  refine ⟨Additive.ofMul (e.hom ≫ b),?_⟩
  apply Additive.toMul.injective
  change (e.hom ≫ b) ≫ (raw i).hom.hom = e.hom ≫ Additive.toMul (f x)
  rw [Category.assoc,hb]

#print axioms realize

variable [IsAlgClosed K]

variable (K) in
def unit : base K ≅ 𝟙_ (Over (Spec (.of K))) := by
  let i := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  have hi : IsIso i := (ConcreteCategory.isIso_iff_bijective i).mpr
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have e : IsIso (base K).hom := inferInstanceAs (IsIso (Spec.map i))
  exact Over.isoMk (asIso (base K).hom) (Category.comp_id _)

def rational (B : AV K) : B.Points →+ Additive (Pt B.G.X) where
  toFun x := Additive.ofMul ((unit K).inv ≫ Additive.toMul x)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (unit K).inv)
  map_add' _ _ := congrArg Additive.ofMul (MonObj.comp_mul _ _ _)

variable {H : Type} [AddCommGroup H] (b : H →+ B.Points)

def space := Orbit.closed ((rational B).comp b)

theorem integral (d : ∀ n : ℕ, 0 < n → ∀ y : H, ∃ x, n • x = y) :
    IsIrreducible (space b : Set B.G.X.left) :=
  Orbit.irreducible _ d

theorem result (d : ∀ n : ℕ, 0 < n → ∀ y : H, ∃ x, n • x = y)
    (g : ℕ) (h : topologicalKrullDim (ClosedSet.locus (space b)) ≤ (g : WithBot ℕ∞)) :
    ∃ (Y : AV K) (i : Y.Hom B), Y.dim ≤ g ∧ Function.Injective (pts i) ∧
      ∀ x, ∃ y, pts i y = b x := by
  obtain ⟨Y,i,le,inj,pt⟩ := realize ((rational B).comp b) (unit K) (integral b d) g h
  refine ⟨Y,i,le,inj,fun x => ?_⟩
  obtain ⟨y,hy⟩ := pt x
  refine ⟨y,hy.trans ?_⟩
  change Additive.ofMul ((unit K).hom ≫ (unit K).inv ≫ Additive.toMul (b x)) = b x
  rw [Iso.hom_inv_id_assoc]
  rfl

#print axioms unit
#print axioms rational
#print axioms integral
#print axioms result

end Coleman.GroundHull
end
