import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FermatResidueRigidity

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

/-- Numerator after clearing the simple poles of a logarithmic derivative. -/
noncomputable def numerator (s : Finset K) (c : K → K) : K[X] :=
  ∑ a ∈ s, C (c a) * ∏ b ∈ s.erase a, (X - C b)

theorem numerator_degree {s : Finset K} (c : K → K) :
    (numerator s c).natDegree ≤ s.card - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  calc
    _ ≤ (C (c a)).natDegree + (∏ b ∈ s.erase a, (X - C b)).natDegree :=
      natDegree_mul_le
    _ ≤ s.card - 1 := by
      simp [Finset.card_erase_of_mem ha]

/-- Vanishing to order at least the number of possible simple poles
forces every residue to vanish. -/
theorem residues_zero (s : Finset K) (c : K → K) (z : K) (n : ℕ)
    (hn : s.card ≤ n) (hd : (X - C z)^n ∣ numerator s c) :
    ∀ a ∈ s, c a = 0 := by
  intro a ha
  have hzero : numerator s c = 0 := by
    by_contra hne
    have le := natDegree_le_of_dvd hd hne
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at le
    have hu := numerator_degree (s := s) c
    have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
    omega
  have he := congrArg (eval a) hzero
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    eval_zero] at he
  rw [Finset.sum_eq_single a] at he
  · apply (mul_eq_zero.mp he).resolve_right
    exact Finset.prod_ne_zero_iff.mpr fun b hb =>
      sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
  · intro b hb hba
    have mem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    rw [Finset.prod_eq_zero mem (sub_self a), mul_zero]
  · exact fun h => (h ha).elim

omit [DecidableEq K] in
/-- A polynomial whose evaluation at each sample point agrees with one of
a fixed list of scalar multiples of a template agrees identically with a
member of that list once the sample size exceeds the degree budget. -/
theorem scalar_from_samples (f g : K[X]) (points scalars : Finset K) (d : ℕ)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (samples : ∀ z ∈ points, ∃ a ∈ scalars, f.eval z = a * g.eval z)
    (size : scalars.card * d < points.card) :
    ∃ a ∈ scalars, f = C a * g := by
  let P : K[X] := ∏ a ∈ scalars, (f - C a * g)
  have deg (a : K) : (f - C a * g).natDegree ≤ d := by
    exact (natDegree_sub_le _ _).trans (max_le hf ((natDegree_C_mul_le _ _).trans hg))
  have bound : P.natDegree ≤ scalars.card * d := by
    calc
      _ ≤ ∑ a ∈ scalars, (f - C a * g).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _a ∈ scalars, d := Finset.sum_le_sum fun a _ => deg a
      _ = _ := by simp
  have van : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P points _ (bound.trans_lt size)
    intro z hz
    obtain ⟨a, ha, he⟩ := samples z hz
    simp only [P, eval_prod, eval_sub, eval_mul, eval_C]
    exact Finset.prod_eq_zero ha (sub_eq_zero.mpr he)
  obtain ⟨a, ha, he⟩ := Finset.prod_eq_zero_iff.mp van
  exact ⟨a, ha, sub_eq_zero.mp he⟩

#print axioms scalar_from_samples
#print axioms residues_zero

end FermatResidueRigidity
