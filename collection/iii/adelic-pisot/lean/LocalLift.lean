import Bounded
import Balance

/-! From one moving finite level through all depths of that prime. -/
namespace SmallPoints
open Subgroup Function
universe u
variable {Γ R B : Type*} [Group Γ] [Group R] [Group B]
    (H F : Subgroup Γ) (π : Γ →* R) (f : π.ker →* B)

abbrev inside (H : Subgroup Γ) (π : Γ →* R) : Subgroup π.ker :=
  H.comap π.ker.subtype

def projects (H : Subgroup Γ) (π : Γ →* R) (f : π.ker →* B) :=
  Function.Surjective (f.comp (inside H π).subtype)

structure Level where
  G : Type u
  T : Type u
  [grpG : Group G]
  [grpT : Group T]
  [finG : Finite G]
  [finT : Finite T]
  p : ℕ
  prime : p.Prime
  good : 4 < p
  l : Γ →* G
  r : G →* T
  red : B →* T
  detect : ∀ g, l g ∈ F.map l → g ∈ F
  compat : ∀ g : π.ker, r (l g.val) = red (f g)
  D : Subgroup T
  derived : ⁅(F.map l).map r,(F.map l).map r⁆ = D
  gen : D ≤ Subgroup.closure {x : T | x ∈ (F.map l).map r ∧ x^p = 1}
  perfect : ⁅D,D⁆ = D
  lift : ∀ U : Subgroup B, D ≤ U.map red → U = ⊤
  estimate : Estimate (H.map l).index

attribute [instance] Level.grpG Level.grpT Level.finG Level.finT

theorem projects_of_level (derived : ⁅F,F⁆ ≤ π.ker) (d : Level H F π f) :
    projects H π f := by
  have h := residual (H.map d.l) (F.map d.l) d.r d.prime d.good d.D
    d.derived d.gen d.perfect (d.estimate.h+1) d.estimate.L (d.estimate.L/50)
    d.estimate.pos d.estimate.small (by linarith)
    (d.estimate.combine (H.map d.l).index_ne_zero_of_finite)
  have eq : H.map d.l ⊓ F.map d.l = (H ⊓ F).map d.l := by
    refine le_antisymm ?_ (Subgroup.map_inf_le _ _ _)
    rintro x ⟨⟨g,hg,rfl⟩,mem⟩
    exact ⟨g,⟨hg,d.detect _ mem⟩,rfl⟩
  rw [eq,← Subgroup.map_commutator] at h
  apply MonoidHom.range_eq_top.mp
  apply d.lift
  rw [← h]
  rintro x ⟨t,⟨g,hg,rfl⟩,rfl⟩
  have ng := derived (Subgroup.commutator_mono
    (show H ⊓ F ≤ F from inf_le_right) inf_le_right hg)
  have gh : g ∈ H := ((H ⊓ F).commutator_le_self hg).1
  exact ⟨f ⟨g,ng⟩, ⟨⟨⟨g,ng⟩,gh⟩,rfl⟩, (d.compat ⟨g,ng⟩).symm⟩

#print Level
#print projects
#check projects_of_level
#print axioms projects_of_level
end SmallPoints
