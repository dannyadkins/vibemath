import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NoncommRing

/-!
Order and projection arguments for the scarcity manuscript.
Products have different, possibly noncommutative, factors.
-/
namespace Uniformity.Scarcity
open Finset

/-- The right stabilizer of the regular lattice is the order itself. -/
theorem regular_stabilizer {R : Type*} [Ring R] (S : Subring R) (x : R) :
    (∀ y ∈ S, y*x ∈ S) ↔ x ∈ S := by
  constructor
  · intro h
    simpa only [one_mul] using h 1 S.one_mem
  · exact fun hx y hy => S.mul_mem hy hx

section Assembly
variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
variable (S : Subring (∀ i, R i)) (d : ∀ i, R i)

/-- Kill any number of other coordinates by successive left multiplications.
The multipliers are allowed to depend on both indices. -/
theorem isolate
    (pair : ∀ i j : ι, i ≠ j → ∃ a ∈ S, a i = d i ∧ a j = 0)
    (single : ∀ (i : ι) (x : R i), ∃ a ∈ S, a i = d i*x)
    (i : ι) (x : R i) (T : Finset ι) (ht : i ∉ T) :
    ∃ b ∈ S, b i = d i ^ (T.card + 1) * x ∧ ∀ j ∈ T, b j = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha,he⟩ := single i x
    exact ⟨a,ha,by simpa using he, by simp⟩
  | @insert j T hj ih =>
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨b,hb,hbi,hbz⟩ := ih ht.2
    obtain ⟨a,ha,hai,haj⟩ := pair i j ht.1
    refine ⟨a*b,S.mul_mem ha hb,?_,?_⟩
    · rw [Pi.mul_apply, hai, hbi, Finset.card_insert_of_notMem hj,
          pow_succ' (d i) (T.card + 1), mul_assoc]
    · intro k hk
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [haj, zero_mul]
      · rw [hbz k hk, mul_zero]

/-- Single block control and pair denominators imply a uniform bound for
the simultaneous order. No compatibility between different lifts is needed. -/
theorem assemble [Fintype ι]
    (pair : ∀ i j : ι, i ≠ j → ∃ a ∈ S, a i = d i ∧ a j = 0)
    (single : ∀ (i : ι) (x : R i), ∃ a ∈ S, a i = d i*x)
    (x : ∀ i, R i) :
    (fun i => d i ^ Fintype.card ι * x i) ∈ S := by
  classical
  have block (i : ι) : ∃ a ∈ S, a i = d i ^ Fintype.card ι * x i ∧
      ∀ j, j ≠ i → a j = 0 := by
    obtain ⟨a,ha,hi,hj⟩ := isolate S d pair single i (x i)
      (univ.erase i) (Finset.notMem_erase _ _)
    refine ⟨a,ha,?_,fun j h => hj j (mem_erase.mpr ⟨h,mem_univ _⟩)⟩
    rwa [card_erase_add_one (mem_univ i),card_univ] at hi
  choose a ha hb hc using block
  have hs : (∑ i, a i) ∈ S := by
    apply Finset.sum_induction
    · exact fun _ _ hu hv => S.add_mem hu hv
    · exact S.zero_mem
    · exact fun i _ => ha i
  have heq : (∑ i, a i) = (fun i => d i ^ Fintype.card ι * x i) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (mem_univ i)]
    · exact hb i
    · exact fun j _ h => hc j i (Ne.symm h)
  exact heq ▸ hs
end Assembly

/-- An intertwiner vanishes on the action of a supported multiplier. -/
theorem pair_kill {M N : Type*} [Zero N] (f : M → N)
    (u : M → M) (v : N → N)
    (h : ∀ x, f (u x) = v (f x)) (hz : ∀ y, v y = 0) (x : M) :
    f (u x) = 0 := (h x).trans (hz _)

/-- If the larger endpoint is charged, counting with a height bound
uses only pairs inside the same box. -/
theorem charged_pairs {X : Type*} [DecidableEq X] {H : X → ℕ}
    (deleted : Finset X) (witness : X → X × X) (pairs : Finset (X × X))
    (hw : ∀ x ∈ deleted, witness x ∈ pairs)
    (he : ∀ x ∈ deleted, x = (witness x).1 ∨ x = (witness x).2)
    (hh : ∀ x ∈ deleted, max (H (witness x).1) (H (witness x).2) ≤ H x)
    (b : ℕ) :
    #(deleted.filter fun x => H x ≤ b) ≤
      2 * #(pairs.filter fun p => max (H p.1) (H p.2) ≤ b) := by
  let T := pairs.filter fun p => max (H p.1) (H p.2) ≤ b
  have hsub : (deleted.filter fun x => H x ≤ b) ⊆ (T.image Prod.fst ∪ T.image Prod.snd) := by
    intro x hx
    obtain ⟨hd,hb⟩ := mem_filter.mp hx
    have hm : witness x ∈ T := mem_filter.mpr ⟨hw x hd,(hh x hd).trans hb⟩
    apply mem_union.mpr
    rcases he x hd with h | h
    · exact .inl (mem_image.mpr ⟨witness x,hm,h.symm⟩)
    · exact .inr (mem_image.mpr ⟨witness x,hm,h.symm⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- Apply the two-coordinate bound to a quotient of the sublattice where
the coordinates in S are already zero. Control of projections from the
whole lattice alone would not give this hypothesis. -/
theorem project_lattice {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    (Λ : Set (∀ i, V i)) (b : ℕ) (i : ι)
    (pair : ∀ (S : Finset ι) (j : ι), i ∉ S → j ∉ S → i ≠ j →
      ∀ y ∈ Λ, (∀ k ∈ S, y k = 0) →
      ∃ z ∈ Λ, z i = b • y i ∧ z j = 0 ∧ ∀ k ∈ S, z k = 0)
    (x : ∀ i, V i) (hx : x ∈ Λ) (T : Finset ι) (hi : i ∉ T) :
    ∃ y ∈ Λ, y i = (b ^ T.card) • x i ∧ ∀ j ∈ T, y j = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp,by simp⟩
  | @insert j S hj ih =>
    rw [mem_insert, not_or] at hi
    obtain ⟨y,hy,hyi,hys⟩ := ih hi.2
    obtain ⟨z,hz,hzi,hzj,hzs⟩ := pair S j hi.2 hj hi.1 y hy hys
    refine ⟨z,hz,?_,?_⟩
    · rw [hzi,hyi,card_insert_of_notMem hj,pow_succ',mul_smul]
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact hzj
      · exact hzs k hk

/-- Recording a general skew endomorphism by an isometry. Here w is
the inverse of 1+L and the adjoint of 1+L is 1-L. -/
theorem cayley_isometry {R : Type*} [Ring R] (L w wStar : R)
    (right : (1 + L)*w = 1) (leftStar : wStar*(1 - L) = 1) :
    (wStar*(1+L))*((1-L)*w) = 1 := by
  have swap : (1+L)*(1-L) = (1-L)*(1+L) := by noncomm_ring
  calc
    _ = wStar * ((1+L)*(1-L)) * w := by simp only [mul_assoc]
    _ = 1 := by rw [swap, ← mul_assoc, leftStar, one_mul, right]

/-- Recovery uses a left inverse of 1+C and does not assume matrices
commute. -/
theorem cayley_recover {R : Type*} [Ring R] (L C t : R)
    (eqn : C * (1+L) = 1-L) (inv : t * (1+C) = 1) :
    t * (1-C) = L := by
  have h : 1-C = (1+C)*L := by
    calc
      _ = (1-L) + L - C := by noncomm_ring
      _ = (1+C)*L := by rw [← eqn]; noncomm_ring
  rw [h, ← mul_assoc, inv, one_mul]

end Uniformity.Scarcity

#print axioms Uniformity.Scarcity.regular_stabilizer
#print axioms Uniformity.Scarcity.isolate
#print axioms Uniformity.Scarcity.assemble
#print axioms Uniformity.Scarcity.pair_kill
#print axioms Uniformity.Scarcity.charged_pairs
#print axioms Uniformity.Scarcity.project_lattice
#print axioms Uniformity.Scarcity.cayley_isometry
#print axioms Uniformity.Scarcity.cayley_recover
