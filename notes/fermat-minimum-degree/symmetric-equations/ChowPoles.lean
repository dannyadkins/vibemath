import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatChow

variable {R : Type*} [CommRing R]

/-- Cleared numerator of the logarithmic derivative of order n+1,
with the sign chosen to give a positive leading term. -/
def poleNum (D : Derivation ℤ R R) (g : R) : ℕ → R
  | 0 => D g
  | n+1 => (n+1 : R) * D g * poleNum D g n - g * D (poleNum D g n)

/-- Logarithmic derivatives add over factors after clearing denominators. -/
theorem poleNum_mul (D : Derivation ℤ R R) (g h : R) (n : ℕ) :
    poleNum D (g*h) n = h^(n+1) * poleNum D g n + g^(n+1) * poleNum D h n := by
  induction n with
  | zero => simp [poleNum, D.leibniz, add_comm]
  | succ n ih =>
    simp only [poleNum, ih, map_add, D.leibniz, D.leibniz_pow, Nat.add_sub_cancel,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    simp only [pow_succ]
    ring

/-- The pole of a single factor has the expected principal coefficient.
Divisibility makes this assertion valid over an arbitrary commutative ring. -/
theorem poleNum_principal (D : Derivation ℤ R R) (g : R) (n : ℕ) :
    g ∣ poleNum D g n - (n.factorial : R) * (D g)^(n+1) := by
  induction n with
  | zero => simp [poleNum]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    use (n+1 : R) * D g * q - D (poleNum D g n)
    simp only [poleNum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination (n+1 : R) * D g * hq

#print axioms poleNum_mul
#print axioms poleNum_principal

end FermatChow
