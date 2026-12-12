import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

namespace FermatOrbitBound

variable {I A : Type*} [AddMonoid A]

/-- Lists of blocks allow arbitrary multiplicities. -/
def digit (f : I → A) : List I → A
  | [] => 0
  | i::l => f i + digit f l

def degree (w : I → ℕ) : List I → ℕ
  | [] => 0
  | i::l => w i + degree w l

/-- Only upper inequalities on the labels are needed. A valid label
at zero is a lower bound for the degree of any nonempty return. -/
theorem label (f : I → A) (w : I → ℕ) (D : A → ℕ)
    (single : ∀ i, D (f i) ≤ w i)
    (step : ∀ i a, D (f i + a) ≤ w i + D a)
    (l : List I) (hne : l ≠ []) : D (digit f l) ≤ degree w l := by
  induction l with
  | nil => contradiction
  | cons i t ih =>
    by_cases ht : t = []
    · subst t
      simpa [digit, degree] using single i
    · exact (step i _).trans (Nat.add_le_add_left (ih ht) _)

theorem no_short_return (f : I → A) (w : I → ℕ) (D : A → ℕ)
    (single : ∀ i, D (f i) ≤ w i)
    (step : ∀ i a, D (f i + a) ≤ w i + D a)
    (l : List I) (hne : l ≠ []) (zero : digit f l = 0) :
    D 0 ≤ degree w l := by
  simpa only [zero] using label f w D single step l hne

/-- A pivot row β with dot product one restricts a dual space to
the annihilator of one more column by q ↦ q - (q · v) β. -/
theorem dual_step {K V : Type*} [Field K] (eval : V → K)
    (subtract : V → K → V → V)
    (action : ∀ x a y, eval (subtract x a y) = eval x - a * eval y)
    (unchanged : ∀ x y, subtract x 0 y = x)
    (b : V) (pivot : eval b = 1) (x : V) :
    eval (subtract x (eval x) b) = 0 ∧
    (eval x = 0 → subtract x (eval x) b = x) := by
  constructor
  · rw [action, pivot, mul_one, sub_self]
  · intro h
    rw [h, unchanged]

#print axioms label
#print axioms no_short_return
#print axioms dual_step

end FermatOrbitBound
