import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace MovingWeil

abbrev Pair := ℚ × ℚ
abbrev Four := Pair × Pair

def cup (a b c d e f g h : ℚ) : Four :=
  ((2*(a*f-b*e), 2*b*(g-h)), (2*(d-c)*e, 2*(c*g+2*d*g+d*h)))

theorem quadFamily (s t : ℚ) : cup s 0 t t 1 0 1 (-3) = 0 := by
  ext <;> simp [cup]
  ring

/-- The four columns indexed by b,d,f,h, at the chosen point. -/
def minor (b d f h : ℚ) : Four :=
  ((2*(f-b), 8*b), (2*d, -2*d+2*h))

theorem firstJet (b d f h u : ℚ) :
    cup 1 (u*b) 1 (1+u*d) 1 (u*f) 1 (-3+u*h) =
     u • minor b d f h + u^2 • ((0,-2*b*h),(0,2*d*h)) := by
  ext <;> simp [cup,minor] <;> ring

theorem minorSplits (x : Four) :
    minor (x.1.2/8) (x.2.1/2) (x.1.1/2+x.1.2/8) (x.2.2/2+x.2.1/2) = x := by
  ext <;> simp [minor] <;> ring

def motion (s t : ℚ) : Pair := (-16*t,-2*s)
theorem motionSplits (x : Pair) : motion (-x.2/2) (-x.1/16) = x := by
  ext <;> simp [motion] <;> ring

theorem twoIndependentRows (x y : Pair) :
    ∃ a b c d : ℚ, motion a b = x ∧ -motion c d = y := by
  exact ⟨_,_,_,_,motionSplits x, (congrArg Neg.neg (motionSplits (-y))).trans (neg_neg y)⟩

/-- Isolate the nontrivial trace-detection step. W is the first
filtration piece, dual to the edge quotient. -/
theorem detectEdge {U W E K : Type*} [Zero U] [Zero E]
    (edge : U → E) (incl : W → U) (pair : U → U → K)
    (dual : W → E → K) (zero : K)
    (exactness : ∀ u, edge u = 0 → ∃ w, incl w = u)
    (compatible : ∀ w u, pair (incl w) u = dual w (edge u))
    (perfect : ∀ w, (∀ e, dual w e = zero) → incl w = 0)
    (eval : U → Prop) (full : ∀ e, ∃ u, eval u ∧ edge u = e)
    (ob : U) (orth : ∀ u, eval u → pair ob u = zero)
    (h : edge ob = 0) : ob = 0 := by
  obtain ⟨w,rfl⟩ := exactness ob h
  apply perfect
  intro e
  obtain ⟨u,hu,rfl⟩ := full e
  rw [← compatible]
  exact orth u hu

/-- A filtered version of the last implicit solve. RX n x y and RY n x y mean
congruence to precision n. The nonlinear remainder gains one order after
the linear part D is subtracted. Completeness is only needed in the source. -/
theorem adicSolve {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (RX : ℕ → X → X → Prop) (RY : ℕ → Y → Y → Prop)
    (all : ∀ x y, RX 0 x y)
    (dec : ∀ n x y, RX (n+1) x y → RX n x y)
    (complete : ∀ a : ℕ → X, (∀ n, RX n (a n) (a (n+1))) → ∃ x, ∀ n, RX n x (a n))
    (sep : ∀ y z, (∀ n, RY n y z) → y = z)
    (trans : ∀ n a b c, RX n a b → RX n b c → RX n a c)
    (symm : ∀ n a b, RX n a b → RX n b a)
    (D : X →+ Y) (L : Y →+ X) (right : ∀ y, D (L y) = y)
    (preserveD : ∀ n x y, RX n x y → RY n (D x) (D y))
    (pres : ∀ n y z, RY n y z → RX n (L y) (L z))
    (F : X → Y)
    (higher : ∀ n x y, RX n x y → RY (n+1) (D x-F x) (D y-F y)) :
    ∃ x, F x = 0 := by
  let g : X → X := fun x => L (D x - F x)
  have contraction : ∀ n x y, RX n x y → RX (n+1) (g x) (g y) :=
    fun n x y h => pres _ _ _ (higher n x y h)
  let a : ℕ → X := Nat.rec 0 (fun _ x => g x)
  have step : ∀ n, RX n (a n) (a (n+1)) := by
    intro n
    induction n with
    | zero => exact all _ _
    | succ n ih => exact contraction n _ _ ih
  obtain ⟨x,hx⟩ := complete a step
  have congr : ∀ n, RX n x (g x) := by
    intro n
    have hc := dec n _ _ (contraction n _ _ (hx n))
    exact trans n _ (a (n+1)) _ (dec n _ _ (hx (n+1))) (symm n _ _ hc)
  have eq : D x = D (g x) := by
    apply sep
    intro n
    exact preserveD n _ _ (congr n)
  change D x = D (L (D x - F x)) at eq
  rw [right] at eq
  exact ⟨x, sub_eq_self.mp eq.symm⟩

end MovingWeil

#print axioms MovingWeil.quadFamily
#print axioms MovingWeil.firstJet
#print axioms MovingWeil.minorSplits
#print axioms MovingWeil.motionSplits
#print axioms MovingWeil.twoIndependentRows
#print axioms MovingWeil.detectEdge
#print axioms MovingWeil.adicSolve
