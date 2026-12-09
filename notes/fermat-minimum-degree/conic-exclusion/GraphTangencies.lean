import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatGraphTangencies
open Polynomial

/-- Two graph points recover both coefficients when the leading coefficient is fixed.
The third identity recovers the unit appearing at a repeated root. -/
theorem chords {K : Type*} [CommRing K] (a b c x z : K) :
    let y := a*x^2+b*x+c
    let v := a*z^2+b*z+c
    b*(x-z) = y-v-a*(x^2-z^2) ∧
    c*(x-z) = x*v-z*y+a*x*z*(x-z) ∧
    (c-a*x^2)*(x-z) = x*v-z*y-a*x*(x-z)^2 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

theorem tangent_unit {K : Type*} [CommRing K] (a b c x y : K) (n : ℕ)
    (hg : y=a*x^2+b*x+c) (hf : x^(n+1)+y^(n+1)=1)
    (hu : x^n + y^n*(2*a*x+b)=0) : y^n*(c-a*x^2)=1 := by
  simp only [pow_succ] at hf
  linear_combination hf - x * hu - y^n * hg

/-- A pair interchanged by residue Frobenius cannot be a critical conjugate pair.
The tangent equation has been multiplied by both nonzero coordinate denominators. -/
theorem inert_impossible {K : Type*} [Field K] (σ : K →+* K) (a z : K)
    (ha : a ≠ 0) (hfix : σ a=a) (hcycle : σ (σ z)=z) (hne : σ z ≠ z)
    (h : σ z*(1-z)+z*(1-σ z)*(a*(z-σ z)-1)=0) : False := by
  have he : (z-σ z)*(a*z-a*z*σ z-1)=0 := by linear_combination h
  have h1 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have h2 := congrArg σ h1
  simp only [map_sub, map_mul, map_zero, map_one, hfix, hcycle] at h2
  apply hne
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show a*(σ z-z)=0 by linear_combination h2 - h1)).resolve_left ha

/-- At a fixed residue root, retaining multiplicity two imposes both congruences. -/
theorem double_conditions {K : Type*} [Field K] (a b c z : K)
    (hs : a*z^2+(b+1)*z+c-1=0) (hd : 2*a*z+b+1=0)
    (hh : 2*a*z*(1-z)=1) :
    (b+1)^2-4*a*(c-1)=0 ∧ (b+a+1)^2+2*a-a^2=0 := by
  constructor
  · linear_combination (b+1+2*a*z)*hd - 4*a*hs
  · linear_combination (b+1+2*a-2*a*z)*hd - 2*a*hh

/-- Modulo the pth power of a residue parameter, the Frobenius powers in
the critical equation are constants. This implication retains multiplicities. -/
theorem critical_chart {K : Type*} [Field K] (p : ℕ) [ExpChar K p]
    (g : K[X]) (z : K) (hz : z^p=z) (hy : (g.eval z)^p=1-z)
    (n : ℕ) (hp : p=n+1) :
    (X-C z)^p ∣ X*g*(X^n+g^n*g.derivative) -
      (C z*g + X*C (1-z)*g.derivative) := by
  have hx : (X-C z)^p ∣ X^p-C z := by
    rw [sub_pow_expChar, ← map_pow, hz]
  have hroot : X-C z ∣ g-C (g.eval z) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  have hg := pow_dvd_pow_of_dvd hroot p
  have hgp : (g-C (g.eval z))^p = g^p - C (1-z) := by
    rw [sub_pow_expChar, ← map_pow, hy]
  rw [hgp] at hg
  have h := dvd_add (hx.mul_right g) (hg.mul_left (X*g.derivative))
  convert h using 1
  rw [hp]
  simp only [pow_succ]
  ring

#print axioms tangent_unit
#print axioms inert_impossible
#print axioms double_conditions
#print axioms critical_chart
end FermatGraphTangencies
