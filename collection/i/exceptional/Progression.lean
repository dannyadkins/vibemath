import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The final arithmetic step in the construction in Section 7.
Write r = -R, s = S and n = p-2. Coordinates are indexed from 0 through n+1. -/
namespace HodgeIndex

/-- Clear the denominators in consecutive differences without using division. -/
lemma differences (r s c : ℤ) (v : ℕ → ℤ) (n : ℕ)
    (eqs : ∀ i ≤ n, s * v (i+1) - r * v i = c) :
    ∀ j ≤ n, s^j * (v (j+1) - v j) = r^j * (v 1 - v 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j ≤ n := by omega
    have step : s * (v (j+2) - v (j+1)) = r * (v (j+1) - v j) := by
      have e := (eqs (j+1) hj).trans (eqs j hj').symm
      rw [mul_sub, mul_sub]
      linarith only [e]
    calc
      _ = s^j * (s * (v (j+2) - v (j+1))) := by rw [pow_succ, mul_assoc]
      _ = r * (s^j * (v (j+1) - v j)) := by rw [step]; ring
      _ = _ := by rw [ih hj', pow_succ']; ring

/-- A nonconstant integral block with a constant return on the nonzero
coordinates forces a large coefficient. The matrix realization and the
coordinate bound are external to this lemma. -/
theorem return_bound {r s c : ℤ} (hr : r ≠ 0) (hs : s ≠ 0)
    (cop : IsCoprime r s) (v : ℕ → ℤ) (n H : ℕ)
    (eqs : ∀ i ≤ n, s * v (i+1) - r * v i = c)
    (nonconstant : ∃ i ≤ n+1, v i ≠ v 0)
    (cap : ∀ i ≤ n+1, (v i).natAbs ≤ H) :
    s^n ∣ v 1 - v 0 ∧ r^n ∣ v (n+1) - v n ∧ r.natAbs^n ≤ 2*H := by
  have diff := differences r s c v n eqs
  have first : v 1 - v 0 ≠ 0 := by
    intro he
    obtain ⟨i,hi,hn⟩ := nonconstant
    apply hn
    clear hn
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := diff i (by omega)
      rw [he, mul_zero] at e
      have d := (mul_eq_zero.mp e).resolve_left (pow_ne_zero i hs)
      exact (sub_eq_zero.mp d).trans (ih (by omega))
  have e := diff n le_rfl
  have last : v (n+1) - v n ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero n hr) first e.symm
  have hcop : IsCoprime (r^n) (s^n) := cop.pow
  have hd : r^n ∣ v (n+1) - v n :=
    hcop.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_right _ _)
  refine ⟨hcop.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_right _ _), hd, ?_⟩
  have h := Int.natAbs_le_of_dvd_ne_zero hd last
  rw [Int.natAbs_pow] at h
  have hh := h.trans (Int.natAbs_sub_le _ _)
  have h1 := cap (n+1) le_rfl
  have h2 := cap n (by omega)
  omega

#print axioms differences
#print axioms return_bound
end HodgeIndex
