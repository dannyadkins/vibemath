import Mathlib.Data.Int.Basic

/-! Finite residue calculations for the six possible rational invariants.
    The integer coordinates are the coefficients on 1, T, T^2. -/
namespace Mirimanoff

abbrev Cubic := ℤ × ℤ × ℤ

/-- Multiply by 1 − T, reducing T³ = w(1 − T). -/
def step (w : ℤ) (v : Cubic) : Cubic :=
  let (a, b, c) := v
  (a - w*c, b - a + w*c, c - b)

def blockPower (w : ℤ) : ℕ → Cubic
  | 0 => (1, 0, 0)
  | n + 1 => step w (step w (blockPower w n))

def traceForm (v : Cubic) : ℤ := -2*v.2.1 + 3*v.2.2

def certificate (w q : ℤ) (e m : ℕ) : Bool := Id.run do
  let v := blockPower w m
  let h := q^e
  return v.1 % q != 0 && v.2.1 % h == 0 && v.2.2 % h == 0 &&
    (traceForm v) % (q*h) != 0 &&
    (List.range (m-1)).all fun i => traceForm (blockPower w (i+1)) % h != 0

/-- Kernel evaluation of every residue used in the lifting proof. -/
theorem six_certificates :
    certificate 3 2 4 28 = true ∧ certificate 5 3 2 13 = true ∧
    certificate 6 3 1 3 = true ∧ certificate 10 3 2 4 = true ∧
    certificate 15 3 1 3 = true ∧ certificate 30 19 1 3 = true := by
  decide

#print axioms six_certificates
end Mirimanoff
