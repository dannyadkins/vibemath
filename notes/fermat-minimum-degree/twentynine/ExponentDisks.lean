import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FermatExponentDisks
open Polynomial
open scoped Polynomial

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩
abbrev F := ZMod 29

noncomputable def mixedQuartic : F[X] := X^4 - 22*X^3 + 66*X^2 - 30*X + 1

private def linRem (a b : F) := -a^3+2*a*b-22*(a^2-b)-66*a-30
private def constRem (a b : F) := b^2-a^2*b-22*a*b-66*b+1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem remainders : ∀ a b : F, linRem a b ≠ 0 ∨ constRem a b ≠ 0 := by decide

private theorem no_roots : ∀ a : F, a^4 - 22*a^3 + 66*a^2 - 30*a + 1 ≠ 0 := by decide

theorem quartic_irreducible : Irreducible mixedQuartic := by
  have hm : mixedQuartic.Monic := by unfold mixedQuartic; monicity <;> decide
  have hd : mixedQuartic.natDegree = 4 := by unfold mixedQuartic; compute_degree!
  have h1 : mixedQuartic ≠ 1 := by intro h; simp [h] at hd
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro q hq hn hdiv
  rw [hd, Finset.mem_Ioc] at hn
  have cases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases cases with h | h
  · have qeq := hq.eq_X_add_C h
    have hz : mixedQuartic.IsRoot (-q.coeff 0) := by
      have hr : (X + C (q.coeff 0)).IsRoot (-q.coeff 0) := by simp [Polynomial.IsRoot.def]
      rw [← qeq] at hr
      exact hr.dvd hdiv
    apply no_roots (-q.coeff 0)
    simpa [mixedQuartic, Polynomial.IsRoot.def] using hz
  · let a := q.coeff 1
    let b := q.coeff 0
    have qeq : q = X^2 + C a*X + C b := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, h]
      have hl : q.coeff 2 = 1 := h ▸ hq.coeff_natDegree
      simp [Finset.sum_range_succ, hl, a, b]
      ring
    let remd : F[X] := C (linRem a b)*X + C (constRem a b)
    have eq : mixedQuartic - q*(X^2 + C (-22-a)*X + C (66-b+22*a+a^2)) = remd := by
      rw [qeq]
      simp [mixedQuartic, remd, linRem, constRem, Polynomial.C_ofNat]
      ring
    have hr : q ∣ remd := eq ▸ dvd_sub hdiv (dvd_mul_right _ _)
    have hdeg : remd.natDegree ≤ 1 := by dsimp [remd]; compute_degree
    have hz : remd = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hr hne
      omega
    have hlin := congrArg (fun v : F[X] => v.coeff 1) hz
    have hc := congrArg (fun v : F[X] => v.coeff 0) hz
    simp [remd] at hlin hc
    exact (remainders a b).elim (fun ne => ne hlin) (fun ne => ne hc)

#print axioms quartic_irreducible

/-- First-step divisibility and global kernel points suffice for every local division. -/
theorem all_local_divisions {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (loc : G →+ H) (a : G →+ G) (b : H →+ H)
    (comm : ∀ g, b (loc g) = loc (a g))
    (first : ∀ g y, b y = loc g → ∃ x, a x = g)
    (ker : ∀ y, b y = 0 → y ∈ loc.range)
    (n : ℕ) (y : H) (hy : ((fun x => b x)^[n]) y ∈ loc.range) : y ∈ loc.range := by
  have step (x : H) (hx : b x ∈ loc.range) : x ∈ loc.range := by
    obtain ⟨g, hg⟩ := hx
    obtain ⟨v, hv⟩ := first g x hg.symm
    have hk : b (x - loc v) = 0 := by rw [map_sub, comm, hv, hg, sub_self]
    obtain ⟨u, hu⟩ := ker _ hk
    exact ⟨u + v, by rw [map_add, hu, sub_add_cancel]⟩
  induction n generalizing y with
  | zero => exact hy
  | succ n ih =>
    exact step y (ih (b y) (by simpa only [Function.iterate_succ_apply] using hy))

#print axioms all_local_divisions
end FermatExponentDisks
