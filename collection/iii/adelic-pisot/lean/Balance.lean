import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A single finite determinant suffices for the index bound.
The logarithms of its local absolute values are in three groups.
There is no uniformity requirement on the integer m or the row errors. -/
namespace SmallPoints

structure Estimate (n : ℕ) where
  d : ℕ
  m : ℕ
  pairs : ℕ
  b : ℕ
  h : ℝ
  L : ℝ
  arch : ℝ
  other : ℝ
  collision : ℝ
  excess : ℝ
  errA : ℝ
  errV : ℝ
  errQ : ℝ
  ua : ℝ
  uv : ℝ
  degree : 0 < d
  jets : 2 ≤ m
  height : 0 ≤ h
  pos : 0 < L
  small : 100*(h+1) ≤ 101*L
  many : 49*d ≤ 100*pairs
  twist : (n:ℝ)*b ≤ (d:ℝ)*m+excess
  product : arch + other + collision = 0
  infinite : 2*arch ≤ 2*(m:ℝ)*b*(h+1) + d*(m:ℝ)^2*ua + errA
  vertical : 2*other ≤ d*(m:ℝ)^2*uv + errV
  gain : 2*collision ≤ errQ - pairs*(m:ℝ)^2*L
  cheap : 100*(ua+uv) ≤ L
  negligible : 100*(errA+errV+errQ+2*(m:ℝ)*excess*(h+1)) ≤ d*(m:ℝ)^2*L
  nonneg : 0 ≤ excess

theorem Estimate.combine {n : ℕ} (hn : n ≠ 0) (w : Estimate n) :
    (n:ℝ) * (49*w.L-100*(w.L/50)) ≤ 200*(w.h+1) := by
  have dn : (0:ℝ) < w.d := by exact_mod_cast w.degree
  have mp : (0:ℝ) < w.m := by exact_mod_cast (show 0 < w.m from Nat.zero_lt_of_lt w.jets)
  have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ht := w.height
  have lpos := w.pos
  have costs := mul_le_mul_of_nonneg_left w.cheap (show 0 ≤ (w.d:ℝ)*w.m^2 by positivity)
  have enough : 49*(w.d:ℝ) ≤ 100*w.pairs := by exact_mod_cast w.many
  have lower := mul_le_mul_of_nonneg_right enough (show 0 ≤ (w.m:ℝ)^2*w.L by positivity)
  have raw : 47*(w.d:ℝ)*w.m^2*w.L + 200*w.m*w.excess*(w.h+1) ≤
      200*w.m*w.b*(w.h+1) := by
    linarith only [w.product,w.infinite,w.vertical,w.gain,w.negligible,costs,lower]
  have ov := w.nonneg
  have factor : 0 ≤ 200*(w.m:ℝ)*w.excess*(w.h+1) := by positivity
  have over := mul_le_mul_of_nonneg_right np factor
  have mul := mul_le_mul_of_nonneg_left raw (show 0 ≤ (n:ℝ) by positivity)
  have rb := mul_le_mul_of_nonneg_right w.twist
    (show 0 ≤ 200*(w.m:ℝ)*(w.h+1) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (w.d:ℝ)*w.m^2 by positivity)
  linarith only [over,mul,rb]

#print Estimate
#check Estimate.combine
#print axioms Estimate.combine
end SmallPoints
