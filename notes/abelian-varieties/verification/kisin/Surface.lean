import kisin.Cycle
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The obstruction on four by four matrices, with the actual trace and the
sixteen trace-dual pairs. The starting data and polynomial identities are
specified separately so the point of contact with local comparison is explicit. -/
namespace IntegralFrobenius.Surface
open FrobeniusCycle Filtered Matrix
abbrev Idx := Fin 4
abbrev Mat (k : Type*) := Matrix Idx Idx k
def w (i : Idx) : ℤ := if i.val < 2 then 0 else 1
theorem binary (i : Idx) : w i = 0 ∨ w i = 1 := by unfold w; split <;> simp
def row (i : Fin 16) := ((finProdFinEquiv (m := 4) (n := 4)).symm i).1
def col (i : Fin 16) := ((finProdFinEquiv (m := 4) (n := 4)).symm i).2
variable {F k I : Type*} [Field F] [Field k] [Fintype I]

structure Equations (v : OrderData F) (p e : ℕ) (I : Type*) (P : Mat k →ₗ[k] Mat k) where
  M : Idx → Idx → F
  R : Idx → Idx → F
  hM : ∀ i j, v.lower 0 (M i j)
  hR : ∀ i j, v.lower (-(e : ℤ)) (R i j)
  next : I → I
  T : I → Entry Idx → F
  eq : ∀ i z, (T i z)^p = transform M R (T (next i)) z
  start : I
  U : Idx → Idx → F
  U' : Idx → Idx → F
  V : Idx → Idx → F
  V' : Idx → Idx → F
  hU : ∀ i j, v.lower 0 (U i j)
  hU' : ∀ i j, v.lower 0 (U' i j)
  hV : ∀ i j, v.lower 0 (V i j)
  hV' : ∀ i j, v.lower 0 (V' i j)
  B : Entry Idx → F
  c : Entry Idx → F
  defB : B = transform V V' (T (next start))
  nc : ∀ a, c a ≠ 0
  ordc : ∀ a, v.ord (c a) = e * shift w a
  diagonal : ∀ a, B a * c a = transform U' U (fun b => (T start b)^p) a
  red : F → k
  rzero : red 0 = 0
  rpos : ∀ x, 0 < v.ord x → red x = 0
  coeff : ∀ x i j, P x i j = ∑ a, ∑ b, red (B ((i,j),(a,b))) * x a b

def operator (P : Mat k →ₗ[k] Mat k) :=
  contracted P (fun i => unitEntry k (row i) (col i)) (fun i => unitEntry k (col i) (row i))

structure Identities (P : Mat k →ₗ[k] Mat k) : Prop where
  trZero : ∀ x, trace (P x) = 0
  idem : ∀ x, P (P x) = P x
  inv : ∀ x y, P (comm (P x) y) = comm (P x) (P y)
  cert : ∀ z, let T := operator P
    T (T (T z)) - (20 : k) • T (T z) + (108 : k) • T z - (144 : k) • z =
      ((-36 : k) * trace z) • (1 : Mat k)
  quartic : ∀ x, 100 * trace ((P x)^4) = 41 * (trace ((P x)^2))^2

theorem exclusion (v : OrderData F) {p e : ℕ} (ram : 2*(e : ℤ) < (p : ℤ)-1)
    (he : 0 < e) (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (P : Mat k →ₗ[k] Mat k) (a : Equations v p e I P) (h : Identities P) : False := by
  have comp := (firstReduction v ram (by omega) a.M a.R a.hM a.hR a.next a.T a.eq
    a.start a.U a.U' a.V a.V' a.hU a.hU' a.hV a.hV' w binary a.B a.c a.defB a.nc
    a.ordc a.diagonal a.red a.rzero a.rpos P a.coeff).2
  have ht : trace (grade k w) = 2 := by
    rw [grade, trace_diagonal, Fin.sum_univ_four]
    norm_num [w]
  have ho : trace (1 : Mat k) = 4 := by simp [trace_one, Idx]
  exact excludeFiltered P (grade k w) comp _ _ (oppositeUnits w binary row col)
    two three (traceLinearMap Idx k k) ho ht h.trZero (gradeSquare w binary)
    h.idem h.inv h.cert h.quartic

#print axioms exclusion
end IntegralFrobenius.Surface
