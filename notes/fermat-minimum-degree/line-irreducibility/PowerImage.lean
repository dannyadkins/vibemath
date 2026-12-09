import Mathlib.RingTheory.Norm.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatPowerImage

/-- Two fixed distances from zero and one allow at most a point and its
conjugate. Here the four variables encode the two conjugate pairs. -/
theorem two_distances {K : Type*} [Field K] {u u' w w' : K}
    (zero : w*w' = u*u') (one : (1-w)*(1-w') = (1-u)*(1-u')) :
    w = u ∨ w = u' := by
  have hs : w + w' = u + u' := by linear_combination zero - one
  have hp : (w-u)*(w-u') = 0 := by linear_combination w * hs - zero
  simpa only [sub_eq_zero] using mul_eq_zero.mp hp

/-- The two rotation multipliers reconstruct the powered Fermat point. -/
theorem collision_coordinates {K : Type*} [Field K] {a b u v : K}
    (hne : a ≠ b) (base : u+v=1) (rot : a*u+b*v=1) :
    u=(1-b)/(a-b) ∧ v=(a-1)/(a-b) := by
  constructor
  · apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    linear_combination rot - b * base
  · apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    linear_combination a * base - rot

private theorem commute_powers {K : Type*} [Field K] (x : K) (k : ℤ) (p : ℕ) :
    (x^k)^p = (x^p)^k := by
  calc
    (x^k)^p = (x^k)^(p:ℤ) := (zpow_natCast _ p).symm
    _ = x^(k*(p:ℤ)) := (zpow_mul x k p).symm
    _ = (x^p)^k := by rw [mul_comm, zpow_mul, zpow_natCast]

/-- In an extension of degree coprime to p, an element of the base which
acquires a pth root already has a pth root in the base. -/
theorem descend_power {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {a : K} (ha : a ≠ 0) {x : L} {p : ℕ}
    (hx : x^p = algebraMap K L a) (cop : (Module.finrank K L).Coprime p) :
    ∃ y : K, y^p = a := by
  let d := Module.finrank K L
  let w := Algebra.norm K x
  have hw : w^p = a^d := by
    simpa only [map_pow, Algebra.norm_algebraMap, w, d] using congrArg (Algebra.norm K) hx
  have bez : (d:ℤ) * d.gcdA p + (p:ℤ) * d.gcdB p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, show d.gcd p = 1 from cop.gcd_eq_one]
    rfl
  refine ⟨w^(d.gcdA p) * a^(d.gcdB p), ?_⟩
  rw [mul_pow, commute_powers, commute_powers, hw]
  calc
    (a^d)^(d.gcdA p) * (a^p)^(d.gcdB p) =
        a^((d:ℤ)*d.gcdA p + (p:ℤ)*d.gcdB p) := by
          rw [zpow_add₀ ha, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = a := by rw [bez, zpow_one]

end FermatPowerImage

#print axioms FermatPowerImage.two_distances
#print axioms FermatPowerImage.collision_coordinates
#print axioms FermatPowerImage.descend_power
