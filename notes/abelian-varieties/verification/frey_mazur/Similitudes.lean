import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integral eight-square matrices for torsion gluing, including even and composite moduli. -/
namespace FreyMazur
open Matrix
open scoped Matrix

variable {R : Type*} [CommRing R]

/-- Left multiplication in the integral eight-square identity. The first column
recovers the multiplying vector. -/
def oct (x : Fin 8 → R) : Matrix (Fin 8) (Fin 8) R :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let e := x 4
  let f := x 5
  let g := x 6
  let h := x 7
  !![a, -b, -c, -d, -e, -f, -g, -h;
     b,  a, -d,  c, -f,  e,  h, -g;
     c,  d,  a, -b, -g, -h,  e,  f;
     d, -c,  b,  a, -h,  g, -f,  e;
     e,  f,  g,  h,  a, -b, -c, -d;
     f, -e,  h, -g,  b,  a,  d, -c;
     g, -h, -e,  f,  c, -d,  a,  b;
     h,  g, -f, -e,  d,  c, -b,  a]

def norm8 (x : Fin 8 → R) : R :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2

theorem first_column (x : Fin 8 → R) (i : Fin 8) : oct x i 0 = x i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 7600000 in
/-- The matrix identity itself works in characteristic two. -/
theorem gram (x : Fin 8 → R) : (oct x)ᵀ * oct x = norm8 x • (1 : Matrix _ _ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oct, norm8, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem four_squares_mod {n : ℕ} [NeZero n] (u : ZMod n) :
    ∃ a b c d : ZMod n, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = u := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares u.val
  refine ⟨a, b, c, d, ?_⟩
  simpa using congrArg (fun t : ℕ => (t : ZMod n)) h

abbrev Labels (n : ℕ) := Fin 4 → ZMod n
abbrev Mat8 (n : ℕ) := Matrix (Fin 8) (Fin 8) (ZMod n)

theorem extend_four {n : ℕ} [NeZero n] (c : ZMod n) (v : Labels n) :
    ∃ x : Fin 8 → ZMod n, norm8 x = c ∧ ∀ i : Fin 4, x (i.castLE (by decide)) = v i := by
  obtain ⟨a,b,d,e,hs⟩ := four_squares_mod (c - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2))
  refine ⟨![v 0, v 1, v 2, v 3, a, b, d, e], ?_, ?_⟩
  · change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = c
    linear_combination hs
  · intro i
    fin_cases i <;> rfl

/-- Each four-tuple gives a distinct matrix of prescribed Gram multiplier. -/
theorem labelled_matrices {n : ℕ} [NeZero n] (c : ZMod n) :
    ∃ M : Labels n ↪ Mat8 n, ∀ v, (M v)ᵀ * M v = c • (1 : Mat8 n) := by
  choose x hx hfirst using extend_four c
  refine ⟨⟨fun v => oct (x v), ?_⟩, fun v => (gram _).trans (by rw [hx])⟩
  intro v w h
  funext i
  simpa only [first_column, hfirst] using congrArg (fun m : Mat8 n => m (i.castLE (by decide)) 0) h

theorem invertible_of_gram {n : ℕ} (c : (ZMod n)ˣ) (M : Mat8 n)
    (h : Mᵀ * M = (c : ZMod n) • (1 : Mat8 n)) : IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det M).2
  apply Matrix.isUnit_det_of_left_inverse (A := M) (B := (↑(c⁻¹) : ZMod n) • Mᵀ)
  rw [Matrix.smul_mul, h, smul_smul, Units.inv_mul, one_smul]

/-- Any injection of the labels in a finite point set forces this lower bound. -/
theorem many_points {n : ℕ} [NeZero n] {X : Type*} [Fintype X]
    (f : Labels n ↪ X) : n ^ 4 ≤ Fintype.card X := by
  simpa [Labels, ZMod.card] using Fintype.card_le_of_injective f f.injective

#print axioms labelled_matrices
#print axioms invertible_of_gram
#print axioms many_points
end FreyMazur
