import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace FermatRadialCriticalSection
open Polynomial
variable {R : Type*} [CommRing R]

/-- The derivative numerator for Q/P and its Euler combination. -/
noncomputable def diff (P Q : R[X]) : R[X] := P*Q.derivative-P.derivative*Q
noncomputable def slope (k : ℕ) (P Q : R[X]) : R[X] :=
  C (k:R)*P*Q+X*diff P Q
noncomputable def critical (n k : ℕ) (P Q : R[X]) : R[X] :=
  X^n*slope k P Q+diff P Q
noncomputable def control (n : ℕ) (A B : R[X]) : R[X] :=
  C (n:R)*B*A+X*(B.derivative*A-B*A.derivative)

/-- This is the bounded-degree identity for 1+t^(n+1) at all critical ratios. -/
theorem critical_scale (n k : ℕ) (P Q : R[X]) :
    slope k P Q*(1+X^(n+1))-X*critical n k P Q=C (k:R)*P*Q := by
  simp only [critical,pow_succ,slope]
  ring

/-- Removing the long power from the derivative bounds all repeated roots
away from the fixed factors, independently of the Fermat exponent. -/
theorem derivative_control (n : ℕ) (A B : R[X]) :
    let U := X^(n+1)*B+A
    X*B*U.derivative-(C ((n+1:ℕ):R)*B+X*B.derivative)*U =
      -control (n+1) A B := by
  dsimp only
  simp only [control,derivative_add,derivative_mul,derivative_pow_succ,
    derivative_X, Nat.cast_add,Nat.cast_one,C_add,C_1,C_eq_natCast]
  rw [pow_succ]
  ring

#print axioms critical_scale
#print axioms derivative_control
end FermatRadialCriticalSection
