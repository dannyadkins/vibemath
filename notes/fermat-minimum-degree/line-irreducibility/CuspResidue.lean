import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Function.Iterate

namespace FermatCusp

/-- If Frobenius sends a residue unit to a fixed root-of-unity multiple of
itself, the order of that multiplier divides the residue degree. -/
theorem multiplier_order_dvd {K : Type*} [Field K] (σ : K →+* K) {z u : K}
    (hu : u ≠ 0) (hz : σ z = z) (hσ : σ u = z * u) (f : ℕ)
    (hfix : σ^[f] u = u) : orderOf z ∣ f := by
  have step (n : ℕ) : σ^[n] u = z ^ n * u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hz, hσ, pow_succ, mul_assoc]
  apply orderOf_dvd_of_pow_eq_one
  exact mul_right_cancel₀ hu ((step f).symm.trans (hfix.trans (one_mul u).symm))

end FermatCusp

#print axioms FermatCusp.multiplier_order_dvd
