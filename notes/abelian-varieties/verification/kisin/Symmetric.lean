import kisin.Surface

/-!
An independent obstruction to a filtered symmetric power. The only
filtration condition used here is preservation of the strictly lower
block. No contraction or fourth-trace identity occurs in this proof.
-/
namespace IntegralFrobenius.Symmetric
open FrobeniusCycle Filtered Matrix
variable {k F ι : Type*} [Field k] [Field F]

/-- Mixed products of opposite arrow coefficients are integral. Those
with matching indices are units. All upper arrows have the same order. -/
theorem arrowOrders (a b : ι → ℤ) (mixed : ∀ i j, 0 ≤ a i + b j)
    (paired : ∀ i, a i + b i = 0) (i j : ι) : a i = a j := by
  have := mixed i j
  have := mixed j i
  have := paired i
  have := paired j
  omega

/-- Neither of the two extreme scalar inertia actions admits even a
single nonzero value of a pairing with cyclotomic multiplier. -/
theorem scalarInertia {c χ t : k} (unit : χ ≠ 0) (nontrivial : χ ≠ 1)
    (scalar : c = 1 ∨ c = χ) (value : t ≠ 0) (mult : c * c * t = χ * t) : False := by
  have h := mul_right_cancel₀ value mult
  rcases scalar with rfl | rfl
  · exact nontrivial (by simpa using h.symm)
  · exact nontrivial (mul_left_cancel₀ unit (by rw [mul_one]; exact h))

variable [Fintype ι]

/-- A positive-order solution of the unit system is zero. The matrix
used in the equation here is the inverse of the Frobenius matrix. -/
theorem positiveSolution (v : OrderData F) {p : ℕ} (hp : 1 < p)
    (R : ι → ι → F) (integral : ∀ i j, v.lower 0 (R i j))
    (x : ι → F) (pos : ∀ i, v.lower 1 (x i))
    (eq : ∀ i, x i = ∑ j, R i j * (x j)^p) : ∀ i, x i = 0 := by
  classical
  intro i
  by_contra hn
  let s := Finset.univ.filter (fun j => x j ≠ 0)
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image s (fun j => v.ord (x j))
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have na := (Finset.mem_filter.mp ha).2
  have small : v.ord (x a) < (p : ℤ) * v.ord (x a) :=
    lt_mul_of_one_lt_left (by have := pos a na; omega) (by omega)
  let m := v.ord (x a)
  have bound : v.lower (0 + (p : ℤ) * m) (x a) := by
    rw [eq a]
    apply v.total
    intro j
    refine v.mul (integral a j) ?_
    intro nz
    have nj : x j ≠ 0 := fun h => nz (by rw [h,zero_pow (show p ≠ 0 by omega)])
    rw [v.power nj]
    exact mul_le_mul_of_nonneg_left (least j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,nj⟩)) (by omega)
  exact small.not_ge (by simpa [m] using bound na)

variable [DecidableEq ι]
theorem traceObstruction (w : ι → ℤ) (binary : ∀ i, w i = 0 ∨ w i = 1)
    (lo hi : ι) (low : w lo = 0) (top : w hi = 1)
    (P : Matrix ι ι k →ₗ[k] Matrix ι ι k) (h : Compatible P (grade k w))
    (adj : ∀ x y, trace (P x * y) = trace (x * P y))
    (rigid : ∀ x, P x * P x = 0 → P x = 0)
    (generate : (∀ x, preserves (grade k w) (P x)) → ∀ y, preserves (grade k w) y) :
    False := by
  have all : ∀ x, preserves (grade k w) (P x) := by
    intro x
    apply (zeroStep_iff w binary _).mpr
    intro i j lt
    let y := single j i (1 : k)
    have highY : y ∈ high k (grade k w) := by
      apply (oneStep_iff w binary _).mpr
      simpa [y,single,unitEntry,atLeast,eq_comm] using
        (unitWeight (k := k) w j i (t := 1) (by omega))
    have hy := h.oneStep y highY
    have vanish : P y = 0 := rigid y (by
      calc
        _ = P y * (grade k w * P y) := by rw [hy.1]
        _ = 0 := by rw [← mul_assoc,hy.2,zero_mul])
    have zero := adj x y
    rw [vanish,mul_zero,trace_zero] at zero
    simpa [y,trace_mul_single] using zero
  have bad := (zeroStep_iff w binary _).mp (generate all (unitEntry k lo hi)) lo hi
    (by omega)
  simp [unitEntry] at bad

#print axioms arrowOrders
#print axioms scalarInertia
#print axioms positiveSolution
#print axioms traceObstruction
end IntegralFrobenius.Symmetric
