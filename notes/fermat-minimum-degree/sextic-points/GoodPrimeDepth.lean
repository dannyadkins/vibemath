import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace FermatGoodPrimeDepth

/-- The kth finite difference computes the pairing on (1 - sigma)^k. -/
def difference {B : Type*} [AddCommGroup B] (f : ℕ → B) : ℕ → ℕ → B
  | 0, i => f i
  | k + 1, i => difference f k i - difference f k (i + 1)

private theorem iterate_sub {A : Type*} [AddCommGroup A] (L : A →+ A)
    (k : ℕ) (a b : A) : L^[k] (a - b) = L^[k] a - L^[k] b := by
  induction k with
  | zero => rfl
  | succ n hn => simp only [Function.iterate_succ_apply', hn, map_sub]

theorem pairing_difference {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σ : A →+ A) (t : A →+ B) (x : A) (k i : ℕ) :
    difference (fun j => t (σ^[j] x)) k i =
      t (((fun a => a - σ a)^[k]) (σ^[i] x)) := by
  let L : A →+ A := AddMonoidHom.id A - σ
  change difference (fun j => t (σ^[j] x)) k i = t (L^[k] (σ^[i] x))
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [difference, ih, ih, Function.iterate_succ_apply' σ,
      Function.iterate_succ_apply L]
    change _ = t (L^[k] (σ^[i] x - σ (σ^[i] x)))
    rw [iterate_sub, map_sub]

/-- If a reduction is a power of L times a class, every higher digit vanishes
once the exponent reaches the length of the finite module. -/
theorem vanishing_digit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (L : A →+ A) (t : A →+ B) (x : A) {h d k : ℕ}
    (kills : ∀ a, L^[h] a = 0) (bound : h ≤ k + d) :
    t (L^[k] (L^[d] x)) = 0 := by
  rw [← Function.iterate_add_apply]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le bound
  rw [hm, Nat.add_comm h m, Function.iterate_add_apply, kills]
  simp

def possible (j : ℕ) : Prop :=
  j % 28 = 4 ∨ j % 28 = 6 ∨ j % 28 = 8 ∨ j % 28 = 10 ∨
  j % 28 = 12 ∨ j % 28 = 14

theorem reference_depth {j : ℕ} (hj : possible j) (digit : 19 + (j+3) < 28) :
    j = 4 := by unfold possible at hj; omega

theorem divisor_depth {j : ℕ} (hj : possible j) (h4 : j ≠ 4) (h6 : j ≠ 6) :
    8 ≤ j ∧ (j ≠ 8 → 10 ≤ j) := by unfold possible at hj; omega

/-- None of the first three possible source weights can equal a coefficient weight
modulo p-1 when the first descent has indices in the upper interval. -/
theorem source_avoids_coefficient {p i a b : ℕ} (hp : 11 ≤ p)
    (low : (p-1)/2 ≤ i) (high : i ≤ p-3) (step : a ≤ 2)
    (bpos : 1 ≤ b) (btop : b ≤ 3) : (i+a) % (p-1) ≠ b := by
  have hle : i+a ≤ p-1 := by omega
  rcases lt_or_eq_of_le hle with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [h, Nat.mod_self]
    omega

#print axioms source_avoids_coefficient
#print axioms pairing_difference
#print axioms vanishing_digit
#print axioms reference_depth
#print axioms divisor_depth

end FermatGoodPrimeDepth
