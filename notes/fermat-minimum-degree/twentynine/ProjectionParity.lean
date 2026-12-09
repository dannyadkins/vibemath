import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin

namespace FermatProjectionParity

abbrev F := ZMod 2
abbrev V := Fin 42 → F

private def bits (n : ℕ) : V := fun i => if n.testBit i.val then 1 else 0

private def marker : V →ₗ[F] F :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 42 => (1600546414592 : ℕ).testBit i.val),
    LinearMap.proj i

/-- The joint shallow columns at the representative with cusp multiplicities 1,2,2. -/
private def columns : Fin 17 → ℕ :=
  ![805363712, 939524099, 2684354570, 2199023304707, 163850,
    747638374400, 817121817551, 2679439307727, 1583706072990,
    3031390480125, 3363930871563, 817334829317, 3099087351065,
    3560444471037, 2722677708555, 3560309326085, 189164825]

private def direction (k : Fin 3) := bits (8790 * 2^(14*k.val))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem column_check : ∀ j, marker (bits (columns j)) = 0 := by decide

private theorem offset_check : marker (bits 723523018677) = 0 := by decide
private theorem direction_check : ∀ k, marker (direction k) = 1 := by decide

/-- A degree-17 lift satisfying this joint first-digit equation has a zero
global log digit in at least one projection. The columns and the offset
are also recomputed from the residue places by the Python certificate. -/
theorem some_digit_zero (c : Fin 17 → F) (b : Fin 3 → F)
    (h : bits 723523018677 + ∑ j, c j • bits (columns j) =
      ∑ k, b k • direction k) : ∃ k, b k = 0 := by
  have hm := congrArg marker h
  simp only [map_add, map_sum, map_smul, column_check, offset_check,
    direction_check, smul_eq_mul, mul_one] at hm
  by_contra! hn
  have hb : ∀ k, b k = 1 := fun k => by
    have only : ∀ a : F, a ≠ 0 → a = 1 := by decide
    exact only _ (hn k)
  simp [hb] at hm
  exact (by decide : (0 : F) ≠ 3) hm

#print axioms some_digit_zero
end FermatProjectionParity
