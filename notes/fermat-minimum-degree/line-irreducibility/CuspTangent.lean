import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-!
# Lines reducing to a cusp tangent of the Fermat curve

Let `p` be an odd prime. Suppose a rational line `aX + bY + cZ = 0`
has integral coefficients with `p ∤ b`, `p ∣ c`, and `vₚ(a-b) = 1`.
Its intersection with `X^p + Y^p + Z^p = 0` is a single closed point
of degree `p` over the rationals.

Indeed, in the chart `X = 1`, write `T = Z/X` and clear denominators.
The section polynomial is `b^p (1 + T^p) - (a+cT)^p`. Its leading
coefficient is a unit at `p`, which also rules out a point at infinity.
Each intermediate coefficient contains both a binomial coefficient
divisible by `p` and a positive power of `c`. Write `a = b + pu`
with `p ∤ u`. Modulo `p^3`, the constant term is `-p² u b^(p-1)`
by the binomial theorem. The theorem below rules out a factorization
into positive-degree integer polynomials. Gauss's lemma gives the
same conclusion over the rationals, after absorbing any integer
content into one factor.

Above the dual point `[1:1:0]` modulo `p`, normalize `b = 1` modulo
`p²`. The lifts have `a = 1 + pu` and `c = pv`, with `u,v` modulo `p`.
The argument excludes the `p(p-1)` lifts with `u ≠ 0`; permuting the
coordinates gives the identical test at each of the three cusp tangents.

The Lean proof below establishes the integer polynomial obstruction.
It works in every odd degree and allows arbitrary leading coefficients
prime to `p`. The Fermat coefficient calculation above is a written proof.
-/

namespace FermatLine
open Polynomial

private theorem unequal_degrees {p : ℕ} [Fact p.Prime] {g h : ℤ[X]}
    (hm : 0 < g.natDegree) (hlt : g.natDegree < h.natDegree)
    (hg : ∀ i < g.natDegree, (p : ℤ) ∣ g.coeff i)
    (hh : ∀ i < h.natDegree, (p : ℤ) ∣ h.coeff i)
    (hunit : ¬ (p : ℤ) ∣ g.leadingCoeff)
    (hmid : (p : ℤ)^2 ∣ (g * h).coeff g.natDegree) :
    (p : ℤ)^3 ∣ (g * h).coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self] at hmid
  have hsum : (p : ℤ)^2 ∣ ∑ i ∈ Finset.range g.natDegree,
      g.coeff i * h.coeff (g.natDegree - i) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_two]
    exact mul_dvd_mul (hg i (Finset.mem_range.mp hi)) (hh _ (by omega))
  have hterm := (dvd_add_right hsum).mp hmid
  have hprime := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hh0 : (p : ℤ)^2 ∣ h.coeff 0 :=
    hprime.pow_dvd_of_dvd_mul_right 2 hunit (by
      rw [mul_comm]
      exact hterm)
  rw [mul_coeff_zero, show (p : ℤ)^3 = (p : ℤ) * (p : ℤ)^2 by ring]
  exact mul_dvd_mul (hg 0 hm) hh0

/-- Odd degree and a single Newton slope of numerator two.
The polynomial may have nonunit leading coefficient in the integers. -/
theorem odd_degree_square_obstruction {p : ℕ} [Fact p.Prime] (g h : ℤ[X])
    (hodd : Odd (g*h).natDegree)
    (hlc : ¬ (p : ℤ) ∣ (g*h).leadingCoeff)
    (hlow : ∀ i < (g*h).natDegree, (p : ℤ)^2 ∣ (g*h).coeff i)
    (hconst : ¬ (p : ℤ)^3 ∣ (g*h).coeff 0) :
    g.natDegree = 0 ∨ h.natDegree = 0 := by
  let φ := Int.castRingHom (ZMod p)
  have hl : φ (g*h).leadingCoeff ≠ 0 := fun H =>
    hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp H)
  have hred : (g*h).map φ = monomial (g*h).natDegree (φ (g*h).leadingCoeff) := by
    ext i
    rw [coeff_map, coeff_monomial, Finsupp.single_apply]
    split_ifs with he
    · subst i
      rfl
    · rcases lt_or_gt_of_ne he with hi | hi
      · simp [coeff_eq_zero_of_natDegree_lt hi]
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
          ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans (hlow i hi))
  have hrne : (g*h).map φ ≠ 0 := by simpa [hred] using hl
  rw [Polynomial.map_mul] at hrne
  obtain ⟨hg', hh'⟩ := mul_ne_zero_iff.mp hrne
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg'
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh'
  have htotal := congrArg natTrailingDegree hred
  rw [Polynomial.map_mul, natTrailingDegree_mul hg' hh', natTrailingDegree_monomial hl,
      natDegree_mul hg0 hh0] at htotal
  have gb := ((g.map φ).natTrailingDegree_le_natDegree).trans natDegree_map_le
  have hb := ((h.map φ).natTrailingDegree_le_natDegree).trans natDegree_map_le
  have factorLow (f : ℤ[X]) (he : (f.map φ).natTrailingDegree = f.natDegree) :
      ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i := by
    intro i hi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    exact (coeff_map φ i).symm.trans (coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_eq he.symm))
  have hg := factorLow g (by omega)
  have hh := factorLow h (by omega)
  rw [leadingCoeff_mul] at hlc
  have hgl : ¬ (p : ℤ) ∣ g.leadingCoeff := fun H => hlc (dvd_mul_of_dvd_left H _)
  have hhl : ¬ (p : ℤ) ∣ h.leadingCoeff := fun H => hlc (dvd_mul_of_dvd_right H _)
  rw [natDegree_mul hg0 hh0] at hlow hodd
  obtain ⟨k, hk⟩ := hodd
  by_cases gzero : g.natDegree = 0
  · exact Or.inl gzero
  by_cases hzero : h.natDegree = 0
  · exact Or.inr hzero
  exfalso
  apply hconst
  rcases lt_or_gt_of_ne (show g.natDegree ≠ h.natDegree by omega) with hlt | hlt
  · exact unequal_degrees (by omega) hlt hg hh hgl (hlow _ (by omega))
  · rw [mul_comm g h]
    exact unequal_degrees (by omega) hlt hh hg hhl (by
      rw [mul_comm h g]
      exact hlow _ (by omega))

#print axioms odd_degree_square_obstruction
end FermatLine
