module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact character identities for the icosahedral transfers.
The two square roots of the quadratic character field are kept distinct. -/
@[expose] public section
namespace Icosahedral

inductive Class | id | two | three | fiveA | fiveB deriving DecidableEq, Repr
inductive Row | unit | adj | adj' | tensor | sym4 deriving DecidableEq, Repr

def degree : Row → ℕ
  | .unit => 1 | .adj | .adj' => 3 | .tensor => 4 | .sym4 => 5

def size : Class → ℕ
  | .id => 1 | .two => 15 | .three => 20 | .fiveA | .fiveB => 12

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def phibar : ℝ := (1 - Real.sqrt 5) / 2

noncomputable def traceU : Class → ℝ
  | .id => 2 | .two => 0 | .three => 1 | .fiveA => phi | .fiveB => phibar

noncomputable def traceU' : Class → ℝ
  | .id => 2 | .two => 0 | .three => 1 | .fiveA => phibar | .fiveB => phi

noncomputable def character (i : Row) (c : Class) : ℝ :=
  match i with
  | .unit => 1
  | .adj => match c with
    | .id => 3 | .two => -1 | .three => 0 | .fiveA => phi | .fiveB => phibar
  | .adj' => match c with
    | .id => 3 | .two => -1 | .three => 0 | .fiveA => phibar | .fiveB => phi
  | .tensor => match c with
    | .id => 4 | .two => 0 | .three => 1 | .fiveA | .fiveB => -1
  | .sym4 => match c with
    | .id => 5 | .two => 1 | .three => -1 | .fiveA | .fiveB => 0

/-- Character of each normalized operation, evaluated on two traces and their common determinant. -/
def normalized {K : Type*} [Field K] (i : Row) (t u d : K) : K :=
  match i with
  | .unit => 1
  | .adj => (t^2 - d) / d
  | .adj' => (u^2 - d) / d
  | .tensor => t*u / d
  | .sym4 => (t^4 - 3*d*t^2 + d^2) / d^2

/-- Traces computed on eigenvalue monomials in the symmetric squares, symmetric fourth,
and the tensor product. These polynomial identities also hold for repeated eigenvalues. -/
theorem eigenvalue_traces {K : Type*} [CommRing K] (x y u v : K) :
    (x+y)^2 - x*y = x^2 + x*y + y^2 ∧
    (x+y)^4 - 3*(x*y)*(x+y)^2 + (x*y)^2 = x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 ∧
    (x+y)*(u+v) = x*u + x*v + y*u + y*v := by
  constructor
  · ring
  constructor <;> ring

/-- A common scalar twist of the binary pair cancels in every row. -/
theorem scalar_descent {K : Type*} [Field K] (i : Row) (z t u d : K) (hz : z ≠ 0) (hd : d ≠ 0) :
    normalized i (z*t) (z*u) (z^2*d) = normalized i t u d := by
  cases i <;> simp only [normalized] <;> field_simp

private theorem sqrt5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sqrt5_four : (Real.sqrt 5)^4 = 25 := by
  calc
    (Real.sqrt 5)^4 = ((Real.sqrt 5)^2)^2 := by ring
    _ = 25 := by rw [sqrt5_sq]; norm_num
private theorem sqrt5_three : (Real.sqrt 5)^3 = 5*Real.sqrt 5 := by
  rw [pow_succ, sqrt5_sq]

local macro "gold" : tactic =>
  `(tactic| (first | rfl |
    (norm_num [phi, phibar] <;> ring_nf <;>
       norm_num [sqrt5_sq, sqrt5_four, sqrt5_three] <;> ring)))

theorem transfer_character (i : Row) (c : Class) :
    normalized i (traceU c) (traceU' c) 1 = character i c := by
  cases i <;> cases c <;> simp only [normalized, traceU, traceU', character] <;> gold

/-- Sixty times the character inner product for real-valued class functions. -/
noncomputable def weighted (f g : Class → ℝ) : ℝ :=
  f .id * g .id + 15 * f .two * g .two + 20 * f .three * g .three +
    12 * f .fiveA * g .fiveA + 12 * f .fiveB * g .fiveB

theorem orthogonality (i j : Row) :
    weighted (character i) (character j) = if i = j then 60 else 0 := by
  cases i <;> cases j <;> simp [weighted, character] <;> gold

theorem degree_budget : degree .unit ^ 2 + degree .adj ^ 2 + degree .adj' ^ 2 +
    degree .tensor ^ 2 + degree .sym4 ^ 2 = 60 := by decide

def negativeMultiplicity : Row → ℕ
  | .unit => 0 | .adj | .adj' | .tensor | .sym4 => 2

/-- Multiplicity identities at complex conjugation, including the totally real case. -/
theorem signature_traces (i : Row) :
    character i .id = (degree i : ℝ) ∧
    character i .two = (degree i : ℝ) - 2 * (negativeMultiplicity i : ℝ) := by
  cases i <;> norm_num [character, negativeMultiplicity, degree]

def fixedLetters : Class → ℕ
  | .id => 5 | .two => 1 | .three => 2 | .fiveA | .fiveB => 0

theorem quintic_character (c : Class) :
    (fixedLetters c : ℝ) = 1 + character .tensor c := by
  cases c <;> norm_num [fixedLetters, character]

theorem regular_character (c : Class) :
    character .unit c + 3 * character .adj c + 3 * character .adj' c +
      4 * character .tensor c + 5 * character .sym4 c = if c = .id then 60 else 0 := by
  cases c <;> simp [character] <;> gold

end Icosahedral
