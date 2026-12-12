import kisin.Filtered
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
The matrix realization of the filtered obstruction. The direction of the
weight inequality is fixed by the convention (row, column) for matrix units.
-/
namespace IntegralFrobenius.Filtered
open Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
variable (w : ι → ℤ) (binary : ∀ i, w i = 0 ∨ w i = 1)

def grade (k : Type*) [Field k] (w : ι → ℤ) : Matrix ι ι k :=
  diagonal (fun i => (w i : k))

def atLeast (w : ι → ℤ) (t : ℤ) (x : Matrix ι ι k) : Prop :=
  ∀ i j, w i - w j < t → x i j = 0

include binary in
theorem gradeSquare : grade k w * grade k w = grade k w := by
  unfold grade
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rcases binary i with a | a <;> simp [a]

include binary in
theorem zeroStep_iff (x : Matrix ι ι k) :
    preserves (grade k w) x ↔ atLeast w 0 x := by
  unfold preserves grade
  constructor
  · intro h i j lt
    have e := congrArg (fun y : Matrix ι ι k => y i j) h
    rw [diagonal_mul, mul_diagonal] at e
    have a : w i = 0 := by have := binary i; have := binary j; omega
    have b : w j = 1 := by have := binary i; have := binary j; omega
    simpa [a,b] using e.symm
  · intro h
    ext i j
    rw [diagonal_mul, mul_diagonal]
    rcases binary i with a | a
    · rcases binary j with b | b
      · simp [b]
      · simp [h i j (by omega)]
    · simp [a]

include binary in
theorem oneStep_iff (x : Matrix ι ι k) :
    x ∈ high k (grade k w) ↔ atLeast w 1 x := by
  change (grade k w * x = x ∧ x * grade k w = 0) ↔ _
  unfold grade
  constructor
  · rintro ⟨left,right⟩ i j lt
    rcases binary i with a | a
    · have e := congrArg (fun y : Matrix ι ι k => y i j) left
      rw [diagonal_mul] at e
      simpa [a] using e.symm
    · have b : w j = 1 := by have := binary j; omega
      have e := congrArg (fun y : Matrix ι ι k => y i j) right
      rw [mul_diagonal] at e
      simpa [b] using e
  · intro h
    constructor
    · ext i j
      rw [diagonal_mul]
      rcases binary i with a | a
      · have := binary j
        simp [h i j (by omega)]
      · simp [a]
    · ext i j
      rw [mul_diagonal]
      rcases binary j with b | b
      · simp [b]
      · have := binary i
        simp [h i j (by omega)]

/-- A coefficient vanishes when its output weight is below the input weight. -/
structure Weights (P : Matrix ι ι k →ₗ[k] Matrix ι ι k) : Prop where
  entries : ∃ c : ι → ι → ι → ι → k,
    (∀ x i j, P x i j = ∑ a, ∑ b, c i j a b * x a b) ∧
    (∀ i j a b, w i - w j < w a - w b → c i j a b = 0)

variable (P : Matrix ι ι k →ₗ[k] Matrix ι ι k)

omit [DecidableEq ι] in
theorem respects (hyp : Weights w P) {t : ℤ} {x : Matrix ι ι k} (h : atLeast w t x) :
    atLeast w t (P x) := by
  obtain ⟨c,formula,neg⟩ := hyp.entries
  intro i j lt
  rw [formula]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rcases lt_or_ge (w a - w b) t with l | l
  · rw [h a b l, mul_zero]
  · rw [neg i j a b (lt.trans_le l), zero_mul]

include binary in
theorem compatibleOfWeights (hyp : Weights w P) : Compatible P (grade k w) where
  zeroStep x hx := (zeroStep_iff w binary _).mpr
    (respects w P hyp ((zeroStep_iff w binary x).mp hx))
  oneStep x hx := (oneStep_iff w binary _).mpr
    (respects w P hyp ((oneStep_iff w binary x).mp hx))

def unitEntry (k : Type*) [Field k] (a b : ι) : Matrix ι ι k :=
  Matrix.of (fun i j => if i = a ∧ j = b then 1 else 0)

omit [Fintype ι] in
theorem unitWeight (a b : ι) {t : ℤ} (ht : t ≤ w a - w b) :
    atLeast w t (unitEntry k a b) := by
  intro i j h
  have bad : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl,rfl⟩
    exact h.not_ge ht
  simp [unitEntry,bad]

include binary in
theorem oppositeUnits (r s : Fin 16 → ι) :
    Opposite k (grade k w) (fun i => unitEntry k (r i) (s i))
      (fun i => unitEntry k (s i) (r i)) := by
  intro i
  rcases lt_trichotomy (w (r i)) (w (s i)) with a | a | a
  · exact .inr (.inl ((oneStep_iff w binary _).mpr (unitWeight w _ _ (by omega))))
  · exact .inr (.inr ⟨(zeroStep_iff w binary _).mpr (unitWeight w _ _ (by omega)),
      (zeroStep_iff w binary _).mpr (unitWeight w _ _ (by omega))⟩)
  · exact .inl ((oneStep_iff w binary _).mpr (unitWeight w _ _ (by omega)))

#print axioms gradeSquare
#print axioms zeroStep_iff
#print axioms oneStep_iff
#print axioms respects
#print axioms compatibleOfWeights
#print axioms oppositeUnits
end IntegralFrobenius.Filtered
