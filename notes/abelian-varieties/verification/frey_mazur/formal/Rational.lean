import frey_mazur.formal.ClosedSet

set_option autoImplicit false
noncomputable section
namespace Coleman.Rational
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj AV
variable {K : Type} [Field K]
variable {X Y : Over (Spec (.of K))} {A : AV K}

abbrev Pt (X : Over (Spec (.of K))) := (𝟙_ (Over (Spec (.of K))) ⟶ X)

set_option backward.isDefEq.respectTransparency false
def loc (a : Pt X) : ↥(X.left : Scheme) := (show Spec (.of K) ⟶ X.left from Over.Hom.left a) (IsLocalRing.closedPoint K)

theorem comp (a : Pt X) (f : X ⟶ Y) : loc (a ≫ f) = f.left (loc a) := rfl

theorem noeth (X : Over (Spec (.of K))) [IsProper X.hom] : IsNoetherian X.left :=
  by
    have := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have := QuasiCompact.compactSpace_of_compactSpace X.hom
    exact AlgebraicGeometry.IsNoetherian.mk

theorem dense [IsAlgClosed K] (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] :
    Dense (Set.range (loc (X := X))) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  have d : Dense (closedPoints X.left) := by
    rw [dense_iff_closure_eq,← Set.univ_inter (closedPoints _),
      JacobsonSpace.closure_inter_closedPoints_eq_closure isOpen_univ.isLocallyClosed,closure_univ]
  apply d.mono
  intro x hx
  exact ⟨Over.homMk _ (pointOfClosedPoint_comp X.hom x hx),pointOfClosedPoint_apply _ _ _ _⟩

def carrier (X : Over (Spec (.of K))) (Z : Closeds X.left) : Over (Spec (.of K)) := Over.mk (ClosedSet.inc Z ≫ X.hom)

def inclusion (X : Over (Spec (.of K))) (Z : Closeds X.left) : carrier X Z ⟶ X := Over.homMk (ClosedSet.inc Z) rfl

theorem proper (Z : Closeds X.left) [IsProper X.hom] :
    IsProper (carrier X Z).hom :=
  inferInstanceAs (IsProper (ClosedSet.inc Z ≫ X.hom))

theorem contains (Z : Closeds X.left) (a : Pt (carrier X Z)) :
    loc (a ≫ inclusion X Z) ∈ Z :=
  (ClosedSet.image Z).le ⟨_,rfl⟩

theorem factor [IsAlgClosed K] (Z : Closeds X.left) (g : Y ⟶ X)
    [IsProper Y.hom] [IsReduced Y.left] (h : ∀ y : Pt Y, loc (y ≫ g) ∈ Z) :
    ∃ f : Y ⟶ carrier X Z, f ≫ inclusion X Z = g := by
  have := noeth Y
  have t : ∀ y, g.left y ∈ Z := by
    have sub : Set.range (loc (X := Y)) ⊆ g.left ⁻¹' (Z : Set X.left) :=
      Set.range_subset_iff.mpr h
    exact fun y => closure_minimal sub (Z.isClosed.preimage g.left.continuous) (dense Y y)
  obtain ⟨l,e⟩ := ClosedSet.lift Z g.left t
  have w : l ≫ (carrier X Z).hom = Y.hom := by
    change l ≫ ClosedSet.inc Z ≫ X.hom = _
    rw [← Category.assoc,e,Over.w]
  exact ⟨Over.homMk l w,Over.OverMorphism.ext e⟩

theorem point [IsAlgClosed K] (Z : Closeds X.left) (a : Pt X) :
    loc a ∈ Z ↔ ∃ y : Pt (carrier X Z), y ≫ inclusion X Z = a := by
  refine ⟨fun h => ?_,?_⟩
  · have : IsProper (𝟙_ (Over (Spec (.of K)))).hom := inferInstanceAs (IsProper (𝟙 (Spec (.of K))))
    have : IsReduced (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (IsReduced (Spec (.of K)))
    exact factor Z a (fun y => by rw [Subsingleton.elim y (𝟙 _),Category.id_comp];exact h)
  · rintro ⟨a,rfl⟩
    exact contains Z a

#print axioms dense
#print axioms factor
#print axioms point

end Coleman.Rational
end
