import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FermatInertCharacter

private def standard {K : Type*} [Field K] (x : K) (a c b : ℕ) : K :=
  x ^ a * (x - 1) ^ c * (x ^ 2 - x + 1) ^ b

/-- Reciprocity of the standard cusp and cube-root factors, even when some
of the factors vanish. The exponents a and c count the two visible cusps. -/
theorem reciprocal_standard {K : Type*} [Field K] (x : K) (hx : x ≠ 0)
    (a c b : ℕ) :
    standard x a c b =
      (-1 : K) ^ c * x ^ (2*a + c + 2*b) * standard x⁻¹ a c b := by
  have h₁ : (-1 : K) * x * (x⁻¹ - 1) = x - 1 := by
    field_simp
    ring
  have h₂ : x^2 * ((x⁻¹)^2 - x⁻¹ + 1) = x^2 - x + 1 := by
    field_simp
    ring
  have h₀ : x ^ 2 * x⁻¹ = x := by field_simp
  unfold standard
  conv_lhs =>
    rw [← h₂, ← h₁]
    arg 1
    arg 1
    rw [← h₀]
  simp only [mul_pow, pow_add, pow_mul]
  ring

/-- Character test after reducing a cyclotomic Kummer relation. The exponent
s kills p-th powers, and the two conjugate values have inverse characters. -/
theorem reciprocal_character {G : Type*} [CommGroup G] (x y z w : G)
    (p s k : ℕ) (h : x / y = z ^ k * w ^ p)
    (conj : y ^ s = (x ^ s)⁻¹) (hw : w ^ (p * s) = 1) :
    (x ^ s) ^ 2 = (z ^ s) ^ k := by
  have eq := congrArg (fun t : G => t ^ s) h
  change (x / y) ^ s = (z ^ k * w ^ p) ^ s at eq
  have kill : (w ^ p) ^ s = 1 := by rw [← pow_mul, hw]
  have commute : (z ^ k) ^ s = (z ^ s) ^ k := by
    rw [← pow_mul, Nat.mul_comm k s, pow_mul]
  simpa only [div_pow, conj, div_inv_eq_mul, ← sq, mul_pow, kill, mul_one, commute] using eq

/-- Frobenius with exponent a congruent to -1 modulo p inverts the
s-th power of every value in a group killed by p*s. -/
theorem frobenius_character {G : Type*} [CommGroup G] (x z w : G)
    (a p s k : ℕ) (ha : p ∣ a + 1) (groupOrder : ∀ u : G, u ^ (p*s) = 1)
    (kummer : x / x ^ a = z ^ k * w ^ p) :
    (x ^ s) ^ 2 = (z ^ s) ^ k := by
  apply reciprocal_character x (x ^ a) z w p s k kummer _ (groupOrder w)
  obtain ⟨b, hb⟩ := ha
  have h : (x ^ a) ^ s * x ^ s = 1 := by
    rw [← mul_pow, ← pow_succ, hb, Nat.mul_comm p b, pow_mul, ← pow_mul,
      ← pow_mul, Nat.mul_comm b (p*s), pow_mul, groupOrder,
      one_pow]
  exact eq_inv_of_mul_eq_one_left h

#print axioms frobenius_character
#print axioms reciprocal_standard
#print axioms reciprocal_character
end FermatInertCharacter
