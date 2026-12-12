import Mathlib.Data.List.Range
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace FermatSixtyOne

def patterns : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 2, 1, 0), (0, 1, 2, 0, 1), (0, 6, 1, 0, 0),
   (1, 0, 1, 2, 0), (2, 0, 0, 3, 0), (4, 0, 0, 0, 1)]

/-- The sixth equation leaves only six nonzero patterns of block multiplicities. -/
theorem six_patterns (a b c d e : ℕ)
    (degree : a + b + 2*c + 2*d + 3*e ≤ 8)
    (nonempty : 0 < a+b+c+d+e)
    (digit : (11*a + 57*b + 24*c + 13*d + 17*e) % 61 = 0) :
    (a,b,c,d,e) ∈ patterns := by
  have h : (List.range 3).all (fun w =>
      (List.range 5).all (fun z =>
      (List.range 5).all (fun y =>
      (List.range 9).all (fun x =>
      (List.range 9).all (fun u =>
        decide (u+x+2*y+2*z+3*w ≤ 8 → 0 < u+x+y+z+w →
          (11*u+57*x+24*y+13*z+17*w) % 61 = 0 →
          (u,x,y,z,w) ∈ patterns)))))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h e (by omega) d (by omega) c (by omega) b (by omega) a (by omega)
    degree nonempty digit

variable {K : Type*} [Field K]

def H (t : K) : ℕ → K
  | 0 => 2
  | 1 => 1
  | n+2 => H t (n+1) - t * H t n

/-- This also works for a conjugate pair in a quadratic extension. -/
theorem pair (x y t : K) (h : x*y=t*(x+y)^2) (n : ℕ) :
    x^n + y^n = (x+y)^n * H t n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [H]; ring
  | one => rw [H]; ring
  | more n ih ih' =>
    calc
      _ = (x+y)*(x^(n+1)+y^(n+1)) - x*y*(x^n+y^n) := by ring
      _ = _ := by rw [ih, ih', h, H]; ring

theorem pair_coords (x y : K) :
    x + y + (-1) = x+y-1 ∧ x*y + y*(-1) + (-1)*x = x*y - (x+y) ∧
    x*y*(-1) = -(x*y) := by
  exact ⟨by ring, by ring, by ring⟩

/-- Exponents for inverse powering on the image of the power map. -/
def exponents (j E M : ℕ) : Prop :=
  let Q := 13^j
  let N := Q^2+Q+1
  (61*E+1) % ((Q-1)/(if j = 6 then 61 else 1)) = 0 ∧
  61*M % (N/(if j = 6 then 1 else 61)) = 1 ∧
  Nat.gcd (Q-1) 61 = (if j = 6 then 61 else 1) ∧
  Nat.gcd N 61 = (if j = 6 then 1 else 61)

theorem inverse_check :
    exponents 5 24347 2074736989 ∧ exponents 6 64859 7638718016161 ∧
    exponents 7 57605195 30686352325984 ∧ exponents 8 53490539 6258957632346646 := by
  unfold exponents
  decide +kernel

#print axioms six_patterns
#print axioms pair
#print axioms pair_coords
#print axioms inverse_check

end FermatSixtyOne
