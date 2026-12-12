import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite-level index of the additive span of Galois in the commutant. -/
set_option autoImplicit false
namespace GaloisSpan
variable {V Y ι : Type*} [AddCommGroup V] [AddCommGroup Y]
variable (C : AddSubgroup (AddMonoid.End V)) (e : ι → V)

/-- A matrix is determined by the images of the chosen generators. -/
def evaluate : C →+ (ι → V) where
  toFun c i := c.val (e i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem injective
    (generates : ∀ a b : AddMonoid.End V, (∀ i, a (e i) = b (e i)) → a = b) :
    Function.Injective (evaluate C e) := by
  intro a b h
  exact Subtype.ext (generates _ _ (fun i => congrFun h i))

/-- G is the set of Galois matrices in the commutant C.
q is the quotient by the orbit span, and f is an isogeny back.
The entries of f q act on V and commute with C. -/
theorem index_bound [Fintype ι] (G : Set C) (one : ∃ g ∈ G, ∀ x, g.val x = x)
    (generates : ∀ a b : AddMonoid.End V, (∀ i, a (e i) = b (e i)) → a = b)
    (q : (ι → V) →+ Y) (f : Y →+ (ι → V)) [Finite f.ker]
    (kernel : q.ker = AddSubgroup.closure (evaluate C e '' G))
    (entry : ι → ι → AddMonoid.End V)
    (matrix : ∀ v i, f (q v) i = ∑ j, entry i j (v j))
    (comm : ∀ (c : C) i j x, entry i j (c.val x) = c.val (entry i j x)) :
    (AddSubgroup.closure G).index ≤ Nat.card f.ker := by
  let h := q.comp (evaluate C e)
  rw [← AddMonoidHom.map_closure] at kernel
  have exactKer : h.ker = AddSubgroup.closure G := by
    ext c
    change evaluate C e c ∈ q.ker ↔ _
    rw [kernel, AddSubgroup.mem_map]
    exact ⟨fun ⟨b,hb,he⟩ => injective C e generates he ▸ hb, fun hc => ⟨c,hc,rfl⟩⟩
  have vanish : q e = 0 := by
    obtain ⟨g,hg,ig⟩ := one
    apply AddMonoidHom.mem_ker.mp
    rw [kernel]
    exact ⟨g, AddSubgroup.subset_closure hg, funext fun i => ig (e i)⟩
  have sub : h.range ≤ f.ker := by
    rintro _ ⟨c,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    ext i
    change f (q (evaluate C e c)) i = 0
    rw [matrix]
    change ∑ j, entry i j (c.val (e j)) = 0
    simp only [comm, ← map_sum]
    rw [← matrix, vanish, map_zero]
    exact map_zero c.val
  rw [← exactKer, AddSubgroup.index_ker]
  exact Nat.card_le_card_of_injective (fun x : h.range => (⟨x.val,sub x.property⟩ : f.ker))
    (fun _ _ eq => Subtype.ext (congrArg (fun x : f.ker => x.val) eq))

#print axioms injective
#print axioms index_bound
end GaloisSpan
