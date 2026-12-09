import Mathlib.Tactic

namespace FermatRationalLines

/-- If a line contains every ordering of a nonconstant triple, all three
line coefficients are equal. The four comparisons still work at a zero coordinate. -/
theorem line_of_permutations {K : Type*} [Field K] (u v w x y z : K)
    (h₁ : u*x + v*y + w*z = 0) (h₂ : u*y + v*x + w*z = 0)
    (h₃ : u*z + v*x + w*y = 0) (h₄ : u*z + v*y + w*x = 0)
    (h₅ : u*y + v*z + w*x = 0) (h₆ : u*x + v*z + w*y = 0)
    (hne : ¬ (x = y ∧ y = z)) : u = v ∧ v = w := by
  by_cases xy : x = y
  · have yz : y - z ≠ 0 := sub_ne_zero.mpr (fun h => hne ⟨xy, h⟩)
    have a : (u-v)*(y-z) = 0 := by linear_combination h₅ - h₄
    have b : (v-w)*(y-z) = 0 := by linear_combination h₁ - h₆
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right yz),
      sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right yz)⟩
  · have a : (u-v)*(x-y) = 0 := by linear_combination h₁ - h₂
    have b : (v-w)*(x-y) = 0 := by linear_combination h₃ - h₄
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr xy)),
      sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr xy))⟩

/-- Two constituents larger than half the whole cannot occur, including
two copies of the same constituent. -/
theorem small_constituent {a b total : ℕ} (h : a+b ≤ total) :
    a ≤ total/2 ∨ b ≤ total/2 := by omega

#print axioms line_of_permutations
#print axioms small_constituent
end FermatRationalLines
