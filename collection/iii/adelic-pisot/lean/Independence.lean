import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Simultaneous surjectivity. One coordinate (label 0) may be arbitrary.
Pairwise separation suffices since the other coordinates are perfect. -/
namespace SmallPoints
open Subgroup Function
universe u
def Separated (A B : Type u) [Group A] [Group B] :=
  ∀ (Q : Type u) [Group Q] (f : A →* Q) (g : B →* Q),
    Surjective f → Surjective g → Subsingleton Q

variable {G : Type*} [Group G]
theorem pairwiseKernel {A B : Type u} [Group A] [Group B]
    (f : G →* A) (g : G →* B) (sf : Surjective f) (sg : Surjective g)
    (sep : Separated A B) : g.ker.map f = ⊤ := by
  let N := g.ker.map f
  let : N.Normal := Subgroup.Normal.map inferInstance f sf
  let h := QuotientGroup.mk' N
  have sh : Surjective h := QuotientGroup.mk'_surjective N
  have le : g.ker ≤ (h.comp f).ker := by
    intro a ha
    exact (QuotientGroup.eq_one_iff (N:=N) (f a)).mpr ⟨a,ha,rfl⟩
  let k := g.liftOfSurjective sg ⟨h.comp f,le⟩
  have sk : Surjective k := by
    intro t
    obtain ⟨a,rfl⟩ := sh t
    obtain ⟨x,rfl⟩ := sf a
    exact ⟨g x,MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  have := sep (A ⧸ N) h k sh sk
  apply top_unique
  intro a _
  exact (QuotientGroup.eq_one_iff (N:=N) a).mp (Subsingleton.elim _ _)

variable {B : ℕ → Type u} [∀ i, Group (B i)]
def mute (f : ∀ i, G →* B i) (s : Finset ℕ) : Subgroup G :=
  ⨅ j ∈ s, (f j).ker

theorem mem_mute (f : ∀ i, G →* B i) (s : Finset ℕ) (g : G) :
    g ∈ mute f s ↔ ∀ j ∈ s, f j g = 1 := by
  simp [mute,Subgroup.mem_iInf]

theorem supported (f : ∀ i, G →* B i) (onto : ∀ i, Surjective (f i))
    (sep : ∀ i j, i ≠ 0 → i ≠ j → Separated (B i) (B j))
    (perfect : ∀ i, i ≠ 0 → ⁅(⊤ : Subgroup (B i)),(⊤ : Subgroup (B i))⁆ = ⊤)
    (i : ℕ) (ne : i ≠ 0) (s : Finset ℕ) (outside : i ∉ s) :
    (mute f s).map (f i) = ⊤ := by
  induction s using Finset.induction_on with
  | empty =>
    have e : mute f ∅ = ⊤ := by simp [mute]
    rw [e,Subgroup.map_top,MonoidHom.range_eq_top.mpr (onto _)]
  | @insert j s hj ih =>
    have e : mute f (insert j s) = (f j).ker ⊓ mute f s := by
      ext a
      simp [mem_mute]
    have : (mute f s).Normal := by
      constructor
      intro u hu v
      rw [mem_mute] at hu ⊢
      intro k hk
      simp [hu k hk]
    have w : ⁅(f j).ker,mute f s⁆ ≤ mute f (insert j s) := by
      rw [e]
      exact le_inf (commutator_le_left _ _) (commutator_le_right _ _)
    have z := Subgroup.map_mono (f:=f i) w
    rw [Subgroup.map_commutator, pairwiseKernel (f i) (f j) (onto _) (onto _)
      (sep i j ne (by intro h;subst i;simp at outside)), ih (by simp_all),
      perfect i ne] at z
    exact top_unique z

theorem simultaneous (f : ∀ i, G →* B i) (onto : ∀ i, Surjective (f i))
    (sep : ∀ i j, i ≠ 0 → i ≠ j → Separated (B i) (B j))
    (perfect : ∀ i, i ≠ 0 → ⁅(⊤ : Subgroup (B i)),(⊤ : Subgroup (B i))⁆ = ⊤)
    (target : ∀ i, B i) (s : Finset ℕ) :
    ∃ g : G, ∀ i ∈ s, f i g = target i := by
  suffices aux : ∀ t : Finset ℕ, 0 ∉ t → ∃ g : G, ∀ i ∈ insert 0 t, f i g = target i by
    obtain ⟨g,hg⟩ := aux (s.erase 0) (by simp)
    exact ⟨g,fun i hi => hg _ (by by_cases hh : i = 0 <;> simp_all)⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨g,hg⟩ := onto 0 (target 0)
    exact fun _ => ⟨g, by simpa using hg⟩
  | @insert j t hj ih =>
    intro hz
    simp only [Finset.mem_insert, not_or] at hz
    obtain ⟨g,hg⟩ := ih hz.2
    have m : target j * (f j g)⁻¹ ∈ (mute f (insert 0 t)).map (f j) := by
      rw [supported f onto sep perfect j (Ne.symm hz.1) _ (by simp [hj,Ne.symm hz.1])]
      trivial
    obtain ⟨u,hu,eq⟩ := m
    refine ⟨u*g,fun i hi => ?_⟩
    rw [map_mul]
    by_cases hij : i = j
    · subst i
      rw [eq,inv_mul_cancel_right]
    · have ht : i ∈ insert 0 t := by simpa [hij] using hi
      rw [(mem_mute f _ _).mp hu i ht,one_mul,hg i ht]

#print Separated
#check simultaneous
#print axioms pairwiseKernel
#print axioms supported
#print axioms simultaneous
end SmallPoints
