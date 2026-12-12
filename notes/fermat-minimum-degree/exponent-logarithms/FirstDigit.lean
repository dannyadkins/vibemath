import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatFirstDigit

variable {M : Type*} [AddCommGroup M]

/-- Three consecutive missing graded pieces kill all three leading
coordinates, although there are no restrictions on higher terms. -/
theorem three_missing (F : ℕ → AddSubgroup M) (descending : Antitone F)
    (d : ℕ) (x y z tail : M)
    (hx : x ∈ F d) (hy : y ∈ F (d+1)) (hz : z ∈ F (d+2))
    (ht : tail ∈ F (d+3))
    (gap : ∀ j, d ≤ j → j < d+3 →
      x + (y + (z + tail)) ∈ F j → x + (y + (z + tail)) ∈ F (j+1))
    (skipx : x ∈ F (d+1) → x ∈ F (d+3))
    (skipy : y ∈ F (d+2) → y ∈ F (d+3)) :
    x ∈ F (d+1) ∧ y ∈ F (d+2) ∧ z ∈ F (d+3) := by
  have a : z + tail ∈ F (d+2) :=
    (F _).add_mem hz (descending (by omega : d+2 ≤ d+3) ht)
  have b : y + (z + tail) ∈ F (d+1) :=
    (F _).add_mem hy (descending (by omega : d+1 ≤ d+2) a)
  have t₀ := (F d).add_mem hx (descending (by omega : d ≤ d+1) b)
  have t₁ := gap d le_rfl (by omega) t₀
  have t₂ := gap (d+1) (by omega) (by omega) t₁
  have t₃ := gap (d+2) (by omega) (by omega) t₂
  have x₁ : x ∈ F (d+1) := by simpa using (F _).sub_mem t₁ b
  have x₃ := skipx x₁
  have b₂ : y + (z + tail) ∈ F (d+2) := by
    simpa using (F (d+2)).sub_mem t₂ (descending (by omega : d+2 ≤ d+3) x₃)
  have y₂ : y ∈ F (d+2) := by simpa using (F _).sub_mem b₂ a
  refine ⟨x₁, y₂, ?_⟩
  have b₃ : y + (z + tail) ∈ F (d+3) := by
    simpa using (F (d+3)).sub_mem t₃ x₃
  have a₃ : z + tail ∈ F (d+3) := by simpa using (F _).sub_mem b₃ (skipy y₂)
  simpa using (F _).sub_mem a₃ ht

/-- In the cusp series, a product of j+1 indices that can reach a+pj
must use a strictly higher index. This controls equal-valuation terms. -/
theorem cusp_increase (a p s j k : ℕ) (hs : s < p) (hj : 0 < j)
    (h : a+p*j ≤ k+s*j) : a < k := by
  have := Nat.mul_lt_mul_of_pos_right hs hj
  omega

/-- If all elementary coefficients have valuation ≥ n, the Newton sum of
index a+pj has valuation ≥ n*m with s*m ≥ a+pj. For j ≥ p-1 the loss
from both the binomial denominator and j! is strictly smaller than m-1. -/
theorem cusp_far (p s a j m b : ℕ) (hp : 11 ≤ p) (hs : s+6 ≤ p)
    (ha : 0 < a) (hj : p ≤ j+1) (h : a+p*j ≤ s*m)
    (hb : (p-1)*b ≤ j) : j+b+1 < m := by
  have hsb : s*b ≤ j := (Nat.mul_le_mul_right b (by omega : s ≤ p-1)).trans hb
  have hsj : s ≤ j := by omega
  have hprod := Nat.mul_le_mul_right j hs
  by_contra! he
  have := Nat.mul_le_mul_left s he
  nlinarith

/-- A stronger bound covering all j at once when a > s. -/
theorem cusp_absent (p s a j m b : ℕ) (hs : s+6 ≤ p)
    (ha : s < a) (h : a+p*j ≤ s*m)
    (hb : (p-1)*b ≤ j) : j+b+1 < m := by
  have hsb : s*b ≤ j := (Nat.mul_le_mul_right b (by omega : s ≤ p-1)).trans hb
  have hprod := Nat.mul_le_mul_right j hs
  by_contra! he
  have := Nat.mul_le_mul_left s he
  nlinarith

/-- At either sixth-root center, a term of integrated index m ≥ 2p
has loss at most f+b where f is from the graph and b from division by m. -/
theorem torus_far (p h m n f b : ℕ) (hp : 11 ≤ p) (hh : 2*h+6 ≤ p)
    (hm : 2*p ≤ m) (hn : m ≤ h*n)
    (hf : (p-1)*f ≤ m-2) (hb : 2*p*b ≤ m) : f+b+1 < n := by
  have aux : 2*h ≤ p-1 := by omega
  have ha := Nat.mul_le_mul_right f aux
  have hc := Nat.mul_le_mul_right b (show 4*h ≤ 2*p by omega)
  have hd : 2*h*f ≤ m := by omega
  have hi : 4*h*b ≤ m := by omega
  by_contra! he
  have := Nat.mul_le_mul_left h he
  nlinarith

#print axioms three_missing
#print axioms cusp_increase
#print axioms cusp_far
#print axioms cusp_absent
#print axioms torus_far

end FermatFirstDigit
