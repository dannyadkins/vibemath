import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/- The Fourier variable indexes the samples, independently of the branch variable.
   We work in characteristic zero, permitting the new sample root to be chosen
   independently of the image of the old one. -/
namespace HodgeMark

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

def wave (n : ℕ) (z : K) (d : ℤ) :=
  (∑ t ∈ Finset.range n, (z ^ d) ^ t) / (n : K)

theorem wave_shifts {n : ℕ} (hn : n ≠ 0) {z : K}
    (hz : IsPrimitiveRoot z n) (d : ℤ) :
    wave n z d = if (n : ℤ) ∣ d then 1 else 0 := by
  unfold wave
  have h : (z ^ d) ^ n = (1 : K) := by
    calc
      _ = z ^ (d * n) := by rw [zpow_mul, zpow_natCast]
      _ = (z ^ n) ^ d := by rw [mul_comm, zpow_mul, zpow_natCast]
      _ = 1 := by rw [hz.pow_eq_one, one_zpow]
  by_cases hd : (n : ℤ) ∣ d
  · rw [ite_eq_left hd, (hz.zpow_eq_one_iff_dvd d).mpr hd]
    simp [div_self (Nat.cast_ne_zero.mpr hn : (n : K) ≠ 0)]
  · rw [ite_eq_right hd]
    have hzero := geom_sum_mul (z ^ d) n
    rw [h, sub_self] at hzero
    have hne := sub_ne_zero.mpr (mt (hz.zpow_eq_one_iff_dvd d).mp hd)
    rw [(mul_eq_zero.mp hzero).resolve_right hne, zero_div]

/-- Fourier transformation of one Laurent coefficient, with branch label b
    and integer branch exponent j. r and s are input and output modes. -/
def entry (n : ℕ) (z b a : K) (i j r s : ℤ) :=
  a * b ^ j * wave n z (i + r - s)

theorem conjugate_entry {n : ℕ} (hn : n ≠ 0) {z : K} {u : L}
    (hz : IsPrimitiveRoot z n) (hu : IsPrimitiveRoot u n)
    (f : K →+* L) (b a : K) (i j r s : ℤ) :
    f (entry n z b a i j r s) = entry n u (f b) (f a) i j r s := by
  unfold entry
  rw [wave_shifts hn hz, wave_shifts hn hu, map_mul, map_mul, map_zpow₀]
  split <;> simp

/-- A single coefficient of a tensor power in a sector is a finite sum of
    products, indexed by the admissible choices of input monomials. -/
theorem power_coefficient {n : ℕ} (hn : n ≠ 0) {z : K} {u : L}
    (hz : IsPrimitiveRoot z n) (hu : IsPrimitiveRoot u n)
    (f : K →+* L) {T I : Type*} (A : Finset T) (B : Finset I)
    (a b : T → I → K) (i j r s : T → I → ℤ) :
    f (∑ t ∈ A, ∏ m ∈ B, entry n z (b t m) (a t m)
      (i t m) (j t m) (r t m) (s t m)) =
    ∑ t ∈ A, ∏ m ∈ B, entry n u (f (b t m)) (f (a t m))
      (i t m) (j t m) (r t m) (s t m) := by
  simp only [map_sum, map_prod, conjugate_entry hn hz hu f]

#print axioms wave_shifts
#print axioms conjugate_entry
#print axioms power_coefficient
end HodgeMark
