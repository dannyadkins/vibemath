import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatGraphContent
open Polynomial

/-- The critical equation on the graph x=f(y), where n=p-1. -/
noncomputable def critical (f : ℤ[X]) (n : ℕ) : ℤ[X] := f^n * f.derivative + X^n

/-- This polynomial has degree at most twice the graph degree, independently of n. -/
noncomputable def control (f : ℤ[X]) (n : ℕ) : ℤ[X] :=
  C (n : ℤ) * (X*f.derivative - f) * f.derivative + X*f*f.derivative.derivative

theorem eliminate_power (f : ℤ[X]) (n : ℕ) :
    X * (critical f (n+1)).derivative - C ((n+1 : ℕ) : ℤ) * critical f (n+1) =
      f^n * control f (n+1) := by
  simp only [critical, control, derivative_add, derivative_mul, derivative_pow_succ,
    derivative_X, Nat.cast_add, Nat.cast_one]
  simp only [pow_succ]
  ring

private theorem content_power (f : ℤ[X]) (n : ℕ) : (f^n).content = f.content^n := by
  induction n with
  | zero => simp [content_one]
  | succ n ih => rw [pow_succ, content_mul, ih, pow_succ]

/-- Every prime power dividing all coefficients of the critical equation
also divides the content of the bounded-degree control, even for imprimitive f. -/
theorem critical_content_dvd (f : ℤ[X]) (n : ℕ) :
    (critical f (n+1)).content ∣ (control f (n+1)).content := by
  let g := critical f (n+1)
  let c := g.content
  have hg : C c ∣ g := C_content_dvd g
  have hd : C c ∣ g.derivative := by
    obtain ⟨k, hk⟩ := hg
    rw [hk, derivative_C_mul]
    exact dvd_mul_right _ _
  have hprod : C c ∣ f^n * control f (n+1) := by
    rw [← eliminate_power]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hg _)
  have hcoeff : c ∣ (f^n * control f (n+1)).content := dvd_content_iff_C_dvd.mpr hprod
  rw [content_mul, content_power] at hcoeff
  have hbase : C f.content ∣ f^(n+1) * f.derivative := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (C_content_dvd f) _) _
  obtain ⟨k, hk⟩ := hbase
  obtain ⟨u, hu⟩ := (content_dvd_coeff (p := g) (n+1))
  change (critical f (n+1)).coeff (n+1) = c*u at hu
  simp only [critical, hk, coeff_add, coeff_C_mul, coeff_X_pow_self] at hu
  have hcop : IsCoprime c f.content := by
    refine ⟨u, -k.coeff (n+1), ?_⟩
    linear_combination -hu
  exact (hcop.pow_right (n := n)).dvd_of_dvd_mul_left hcoeff

#print axioms critical_content_dvd
end FermatGraphContent
