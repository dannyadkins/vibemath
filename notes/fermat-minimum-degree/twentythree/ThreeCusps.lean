import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace FermatTwentyThree

/-- Cofactor expansion of the normalized logarithm minor with the known row last. -/
def minor {R : Type*} [CommRing R] (x y z x' y' z' a b c : R) : R :=
  x * (y' * c - z' * b) - y * (x' * c - z' * a) + z * (x' * b - y' * a)

theorem cusp_minor {R : Type*} [CommRing R] (h u a b c : R) :
    minor u (-h*u^2) 0 u (h*u^2) 0 a b c = 2*h*u^3*c := by
  unfold minor
  ring

/-- At depth s=t+1 the determinant has valuation exactly s for odd u and c. -/
theorem cusp_minor_nonzero (t : ℕ) (u c : ℤ) (hu : Odd u) (hc : Odd c)
    (a b : ZMod (2^(t+2))) :
    minor (u : ZMod (2^(t+2))) (-(2^t)*(u:ZMod (2^(t+2)))^2) 0
      u (2^t*(u:ZMod (2^(t+2)))^2) 0 a b c ≠ 0 := by
  rw [cusp_minor]
  intro h
  have h' : (((2:ℤ)*2^t*u^3*c:ℤ) : ZMod (2^(t+2))) = 0 := by simpa using h
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  push_cast at hk
  have hz : (2:ℤ)^(t+1) ≠ 0 := pow_ne_zero _ (by decide)
  have he : (2:ℤ)^(t+1)*(u^3*c) = 2^(t+1)*(2*k) := by
    calc
      _ = 2*2^t*u^3*c := by rw [pow_succ]; ring
      _ = 2^(t+2)*k := hk
      _ = _ := by rw [pow_succ (2:ℤ) (t+1)]; ring
  have he' := mul_left_cancel₀ hz he
  have hodd : Odd (u^3*c) := (hu.pow).mul hc
  rcases hodd with ⟨j,hj⟩
  omega

end FermatTwentyThree
