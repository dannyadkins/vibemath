import frey_mazur.LatticeRigidity
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Module

namespace Coleman
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A denominator prime to the auxiliary level can be cleared on any
invariant intermediate lattice. The supplied integers s,t are a Bézout
certificate for h and m. In the application h = p². -/
theorem intermediate_rigidity (B : LinearMap.BilinForm ℝ W)
    (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (base ambient : AddSubgroup W)
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : ∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite)
    (m : ℕ) (hm : 2 < m) (h s t : ℤ) (bezout : s * h + t * (m : ℤ) = 1)
    (a : W →ₗ[ℝ] W) (preserve : ∀ x y, B (a x) (a y) = B x y)
    (level : ∀ x ∈ ambient, ∃ y ∈ base, h • (a x - x) = (m : ℤ) • y)
    (Δ : Set W) (lower : (base : Set W) ⊆ Δ) (upper : Δ ⊆ (ambient : Set W))
    (stable : ∀ x, a x ∈ Δ ↔ x ∈ Δ) : ∀ x, a x = x := by
  let L := AddSubgroup.closure Δ
  have hbase : base ≤ L := fun _ hx => AddSubgroup.subset_closure (lower hx)
  have hamb : L ≤ ambient := (AddSubgroup.closure_le _).2 upper
  have hinv : L ≤ L.comap a.toAddMonoidHom := by
    apply (AddSubgroup.closure_le _).2
    exact fun x hx => AddSubgroup.subset_closure ((stable x).2 hx)
  have hlev (x : W) (hx : x ∈ L) : ∃ y ∈ L, a x - x = (m : ℝ) • y := by
    obtain ⟨y,hy,he⟩ := level x (hamb hx)
    have hdiff := L.sub_mem (show a x ∈ L from hinv hx) hx
    refine ⟨s • y + t • (a x - x), L.add_mem (L.zsmul_mem (hbase hy) s) (L.zsmul_mem hdiff t), ?_⟩
    calc
      a x - x = (s * h + t * (m : ℤ)) • (a x - x) := by rw [bezout, one_smul]
      _ = s • ((m : ℤ) • y) + t • ((m : ℤ) • (a x - x)) := by
        rw [add_smul, mul_smul, he, mul_smul]
      _ = (m : ℤ) • (s • y + t • (a x - x)) := by
        rw [smul_add, smul_comm s (m : ℤ), smul_comm t (m : ℤ)]
      _ = (m : ℝ) • (s • y + t • (a x - x)) := by rw [Nat.cast_smul_eq_nsmul ℝ, natCast_zsmul]
  have finL (c : ℝ) : {x ∈ L | B x x ≤ c}.Finite :=
    (finite c).subset (fun _ hx => ⟨hamb hx.1, hx.2⟩)
  have fixed := congruence_isometry B positive L finL a preserve m hm hlev
  have onbase : Set.EqOn a (LinearMap.id : W →ₗ[ℝ] W) (base : Set W) :=
    fun _ hx => fixed _ (hbase hx)
  intro x
  exact LinearMap.eqOn_span onbase (show x ∈ Submodule.span ℝ (base : Set W) by simp [spans])

#print axioms intermediate_rigidity
end Coleman
