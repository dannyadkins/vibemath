import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

/-! The integral intersection in the proof of the preliminary adelic bound. -/

namespace Uniformity.Curves

/-- In a compact group K mapping onto a perfect group Q, every element of Q
lifts to a point trivial at *all* stages of a descending sequence of finite
p-group tests. The application takes K to be the inverse image of the plus
group, not the entire integral arithmetic projection. -/
theorem perfectLift
    {K Q : Type*} [Group K] [Group Q] [Group.IsPerfect Q]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Q] [T1Space Q]
    (f : K →* Q) (hf : Function.Surjective f) (cf : Continuous f)
    (p : ℕ) [Fact (Nat.Prime p)]
    (P : ℕ → Type*) [∀ n, Group (P n)] [∀ n, Finite (P n)]
    (hp : ∀ n, IsPGroup p (P n))
    (g : ∀ n, K →* P n) (closed : ∀ n, IsClosed ((g n).ker : Set K))
    (tower : ∀ n, (g (n + 1)).ker ≤ (g n).ker) (y : Q) :
    ∃ x : K, f x = y ∧ ∀ n, g n x = 1 := by
  let C : ℕ → Set K := fun n => (f ⁻¹' {y}) ∩ ((g n).ker : Set K)
  have hclosed (n) : IsClosed (C n) :=
    (isClosed_singleton.preimage cf).inter (closed n)
  have hmono (n) : C (n + 1) ⊆ C n := fun _ h => ⟨h.1, tower n h.2⟩
  have hex (n) : (C n).Nonempty := by
    let : Group.IsNilpotent (P n) := (hp n).isNilpotent
    obtain ⟨i, hi⟩ := Group.IsSolvable.solvable (G := P n)
    have hy : y ∈ (Subgroup.derivedSeries K i).map f := by
      rw [Subgroup.map_derivedSeries_eq hf i, Group.IsPerfect.derivedSeries_eq_top]
      exact Subgroup.mem_top y
    obtain ⟨x, hx, hxy⟩ := hy
    have hg := Subgroup.map_derivedSeries_le_derivedSeries (g n) i
      (show g n x ∈ (Subgroup.derivedSeries K i).map (g n) from ⟨x, hx, rfl⟩)
    rw [hi, Subgroup.mem_bot] at hg
    exact ⟨x, hxy, hg⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hmono hex (hclosed 0).isCompact hclosed
  exact ⟨x, (Set.mem_iInter.mp hx 0).1, fun n => (Set.mem_iInter.mp hx n).2⟩

#print axioms perfectLift
end Uniformity.Curves
