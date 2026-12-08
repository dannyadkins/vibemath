module

public import Sidon324.FourTermInput
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Degree-seven polynomial Sidon sequences

The progression criterion is elementary. The explicit modulus and the
results on pure powers assume Alpöge's four-term height inequality.
-/

@[expose] public section

namespace Sidon324

open Height NumberField
open scoped BigOperators

/-- Equality of sums determines the unordered pair of indices, including multiplicity. -/
def IsSidon (f : ℕ → ℕ) : Prop :=
  ∀ a b c d, f a + f b = f c + f d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A nontrivial positive integral solution of the equal-sums-of-powers equation. -/
structure Collision (k : ℕ) where
  x : Fin 4 → ℤ
  pos : ∀ i, 0 < x i
  sum_eq : x 0 ^ k + x 1 ^ k = x 2 ^ k + x 3 ^ k
  different : ¬ ((x 0 = x 2 ∧ x 1 = x 3) ∨ (x 0 = x 3 ∧ x 1 = x 2))

/-- Dividing all four bases by their gcd preserves a nontrivial collision. -/
private theorem Collision.primitive {k : ℕ} (w : Collision k) :
    ∃ (g : ℤ) (v : Collision k), (∀ i, w.x i = g * v.x i) ∧ Finset.univ.gcd v.x = 1 := by
  classical
  let g := Finset.univ.gcd w.x
  obtain ⟨u, h, hu⟩ := Finset.extract_gcd w.x Finset.univ_nonempty
  have hrep (i) : w.x i = g * u i := h i (Finset.mem_univ _)
  have hg : 0 < g := by
    have hnonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
    have hne : g ≠ 0 := by
      intro hzero
      have := w.pos 0
      rw [hrep 0, hzero, zero_mul] at this
      exact lt_irrefl _ this
    omega
  refine ⟨g, ⟨u, ?_, ?_, ?_⟩, hrep, hu⟩
  · intro i
    exact (mul_pos_iff_of_pos_left hg).mp ((hrep i) ▸ w.pos i)
  · apply mul_left_cancel₀ (pow_ne_zero k hg.ne')
    simpa only [hrep, mul_pow, mul_add] using w.sum_eq
  · intro he
    apply w.different
    simpa only [hrep, mul_right_inj' hg.ne'] using he

private theorem Collision.impossible_of_constant {k : ℕ} (w : Collision k)
    (h : ∀ i, w.x i = w.x 0) : False :=
  w.different (Or.inl ⟨(h 2).symm, (h 1).trans (h 3).symm⟩)

/-- Proposition 1. A bound on primitive collisions gives a Sidon progression. -/
theorem sidon_progression_of_primitive_bound {k m : ℕ} (hm : 0 < m)
    (bound : ∀ v : Collision k, Finset.univ.gcd v.x = 1 → ∀ i, v.x i < (m : ℤ)) :
    IsSidon (fun n => (m * n + 1)^k) := by
  intro a b c d he
  by_contra hn
  let t : Fin 4 → ℕ := ![a, b, c, d]
  let w : Collision k := {
    x := fun i => ((m * t i + 1 : ℕ) : ℤ)
    pos := fun i => by exact_mod_cast Nat.zero_lt_succ _
    sum_eq := by exact_mod_cast he
    different := by simpa [t, hm.ne'] using hn }
  obtain ⟨g, v, hrep, hv⟩ := w.primitive
  have hres (i) : w.x i ≡ 1 [ZMOD (m : ℤ)] := by
    change ((m * t i + 1 : ℕ) : ℤ) ≡ 1 [ZMOD (m : ℤ)]
    push_cast
    exact (Int.modEq_modulus_mul_add_iff.mpr (Int.ModEq.refl _)).symm
  apply v.impossible_of_constant
  intro i
  -- The products agree before reduction modulo m since w.x = g • v.x.
  have heq : w.x i * v.x 0 = w.x 0 * v.x i := by
    rw [hrep i, hrep 0]
    ring
  have hcong : v.x i ≡ v.x 0 [ZMOD (m : ℤ)] := calc
    v.x i ≡ w.x 0 * v.x i [ZMOD (m : ℤ)] := by simpa using ((hres 0).mul_right (v.x i)).symm
    _ = w.x i * v.x 0 := heq.symm
    _ ≡ v.x 0 [ZMOD (m : ℤ)] := by simpa using (hres i).mul_right (v.x 0)
  change v.x i % m = v.x 0 % m at hcong
  simpa only [Int.emod_eq_of_lt (v.pos i).le (bound v hv i),
    Int.emod_eq_of_lt (v.pos 0).le (bound v hv 0)] using hcong

def heightConstant : ℕ := ack 13 30

def modulus : ℕ := 2 ^ (heightConstant + 1)

private def signs : Fin 4 → ℚ := ![1, 1, -1, -1]

/-- Use the coefficients (1, 1, −1, −1) over ℚ. -/
private theorem Collision.height_bound {k : ℕ} (w : Collision k)
    (four : FourTermEquation.Statement) (hk : 7 ≤ k) (h8 : k ≠ 8) :
    (k : ℝ) * logHeight (fun i => (w.x i : ℚ)) ≤ heightConstant := by
  classical
  have hinj (i j : Fin 4) : w.x i ^ k = w.x j ^ k ↔ w.x i = w.x j :=
    pow_left_inj₀ (w.pos i).le (w.pos j).le (by omega)
  have he := w.sum_eq
  have hn := w.different
  have cross : w.x 0 ^ k ≠ w.x 2 ^ k ∧ w.x 0 ^ k ≠ w.x 3 ^ k ∧
      w.x 1 ^ k ≠ w.x 2 ^ k ∧ w.x 1 ^ k ≠ w.x 3 ^ k := by
    have hnp : ¬ ((w.x 0 ^ k = w.x 2 ^ k ∧ w.x 1 ^ k = w.x 3 ^ k) ∨
        (w.x 0 ^ k = w.x 3 ^ k ∧ w.x 1 ^ k = w.x 2 ^ k)) := by simpa only [hinj] using hn
    omega
  have hp (i : Fin 4) : (0 : ℚ) < (w.x i : ℚ) ^ k := by
    exact_mod_cast pow_pos (w.pos i) k
  have heq : ∑ i, signs i * (w.x i : ℚ) ^ k = 0 := by
    have h : (w.x 0 : ℚ)^k + (w.x 1 : ℚ)^k = (w.x 2 : ℚ)^k + (w.x 3 : ℚ)^k := by
      exact_mod_cast he
    simp [Fin.sum_univ_succ, signs]
    linarith
  have hoff (i j : Fin 4) (hij : i ≠ j) :
      signs i * (w.x i : ℚ)^k + signs j * (w.x j : ℚ)^k ≠ 0 := by
    obtain ⟨h02, h03, h12, h13⟩ := cross
    have hc {i j : Fin 4} (h : w.x i ^ k ≠ w.x j ^ k) :
        (w.x i : ℚ)^k ≠ (w.x j : ℚ)^k := by exact_mod_cast h
    have h₁ := hc h02
    have h₂ := hc h03
    have h₃ := hc h12
    have h₄ := hc h13
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [signs] <;> intro hzero
    all_goals first
      | exact h₁ (by linarith only [hzero])
      | exact h₂ (by linarith only [hzero])
      | exact h₃ (by linarith only [hzero])
      | exact h₄ (by linarith only [hzero])
      | linarith only [hzero, hp 0, hp 1, hp 2, hp 3]
  have bound := four ℚ k hk h8 signs (fun i => (w.x i : ℚ))
    (by intro i; fin_cases i <;> decide) heq hoff
  have hc : logHeight signs⁻¹ = 0 := by
    let z : Fin 4 → ℤ := ![1, 1, -1, -1]
    have hg : Finset.univ.gcd z = 1 := by decide
    have hvec : signs⁻¹ = ((↑) : ℤ → ℚ) ∘ z := by
      funext i; fin_cases i <;> norm_num [signs, z]
    rw [hvec, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg]
    have hz : (fun i => |z i|) = (fun _ : Fin 4 => (1 : ℤ)) := by
      funext i; fin_cases i <;> decide
    simp [hz]
  have hunit (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (i : Fin 4) :
      v.valuation ℚ (signs i) = 1 := by
    fin_cases i <;> simp [signs]
  have hcount : FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count
      (F := ℚ) (fun v => ∃ i, v.valuation ℚ (signs i) ≠ 1) = 0 := by
    simp [FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count, hunit]
  unfold FourTermEquation.Arithmetic.PlaneOctic.HeightLe at bound
  rw [hc, hcount, Rat.numberField_discr, Module.finrank_self] at bound
  change (k : ℝ) * logHeight (fun i => (w.x i : ℚ)) ≤ (ack 13 30 : ℕ)
  simpa only [Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero,
    mul_one, zero_add] using bound

/-- In primitive coordinates the logarithmic height bounds each coordinate. -/
private theorem Collision.log_bound {k : ℕ} (v : Collision k)
    (hv : Finset.univ.gcd v.x = 1) (four : FourTermEquation.Statement)
    (hk : 7 ≤ k) (h8 : k ≠ 8) (i : Fin 4) :
    (k : ℝ) * Real.log (v.x i : ℝ) ≤ heightConstant := by
  have hb := v.height_bound four hk h8
  change (k : ℝ) * logHeight (((↑) : ℤ → ℚ) ∘ v.x) ≤ heightConstant at hb
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hv] at hb
  have hm : v.x i ≤ ⨆ j, |v.x j| :=
    (le_abs_self _).trans (Finite.le_ciSup (fun j => |v.x j|) i)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast v.pos i)
    (by exact_mod_cast hm)) (Nat.cast_nonneg k)).trans hb

/-- Theorem 2. One modulus works for all the exponents in the height inequality. -/
theorem sidon_progression (four : FourTermEquation.Statement) {k : ℕ}
    (hk : 7 ≤ k) (h8 : k ≠ 8) : IsSidon (fun n => (modulus * n + 1)^k) := by
  have hM : 0 < modulus := by unfold modulus; positivity
  apply sidon_progression_of_primitive_bound hM
  intro v hv i
  by_contra! hlarge
  have hlog : Real.log (modulus : ℝ) ≤ Real.log (v.x i : ℝ) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hlarge)
  have hb := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)).trans (v.log_bound hv four hk h8 i)
  have hseven : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogM : Real.log (modulus : ℝ) = ((heightConstant : ℝ) + 1) * Real.log 2 := by
    simp [modulus, Real.log_pow]
  have hnonneg : 0 ≤ Real.log (modulus : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hh := (mul_le_mul_of_nonneg_right hseven hnonneg).trans hb
  rw [hlogM] at hh
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) heightConstant)
    (show 0 ≤ 7 * Real.log 2 - 1 by linarith [Real.log_two_gt_d9]), Real.log_two_gt_d9]

/-- The degree-seven witness for Erdős problem 324. -/
noncomputable def sidonPolynomial : Polynomial ℤ :=
  (Polynomial.C (modulus : ℤ) * Polynomial.X + 1)^7

theorem degree_seven : sidonPolynomial.natDegree = 7 := by
  have h : (modulus : ℤ) ≠ 0 := by
    exact_mod_cast (show modulus ≠ 0 by unfold modulus; positivity)
  change ((Polynomial.C (modulus : ℤ) * Polynomial.X + Polynomial.C 1)^7).natDegree = 7
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_linear h]

theorem degree_seven_isSidon (four : FourTermEquation.Statement) :
    IsSidon (fun n => (modulus * n + 1)^7) :=
  sidon_progression four (by decide) (by decide)

/-- Direct integer-polynomial statement, allowing repeated inputs and the index zero. -/
theorem erdos324 (four : FourTermEquation.Statement) :
    ∃ p : Polynomial ℤ, p.natDegree = 7 ∧ ∀ a b c d : ℕ,
      p.eval (a : ℤ) + p.eval (b : ℤ) = p.eval (c : ℤ) + p.eval (d : ℤ) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨sidonPolynomial, degree_seven, ?_⟩
  intro a b c d he
  simp [sidonPolynomial] at he
  apply degree_seven_isSidon four a b c d
  exact_mod_cast he

/-- The ordered-pair formulation in the Formal Conjectures entry for Erdős 324. -/
theorem erdos324_injOn (four : FourTermEquation.Statement) :
    ∃ f : Polynomial ℤ, {(a, b) : ℕ × ℕ | a < b}.InjOn
      fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  obtain ⟨f, _, hf⟩ := erdos324 four
  refine ⟨f, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  change a < b at hab
  change c < d at hcd
  rcases hf a b c d he with ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩
  · rfl
  · omega

/-- Above the explicit height-gap threshold, all positive bases are allowed. -/
theorem sidon_pure_powers (four : FourTermEquation.Statement) {k : ℕ}
    (hk : 7 ≤ k) (h8 : k ≠ 8) (hgap : (heightConstant : ℝ) < k * Real.log 2) :
    IsSidon (fun n => (n + 1)^k) := by
  intro a b c d he
  by_contra hn
  let w : Collision k := {
    x := ![(a : ℤ) + 1, (b : ℤ) + 1, (c : ℤ) + 1, (d : ℤ) + 1]
    pos := by intro i; fin_cases i <;> simp
    sum_eq := by
      change ((a : ℤ) + 1)^k + ((b : ℤ) + 1)^k = ((c : ℤ) + 1)^k + ((d : ℤ) + 1)^k
      exact_mod_cast he
    different := by simpa using hn }
  obtain ⟨_, v, _, hv⟩ := w.primitive
  have hone (i) : v.x i = 1 := by
    by_contra h
    have hi : (2 : ℤ) ≤ v.x i := by have := v.pos i; omega
    have hl : Real.log 2 ≤ Real.log (v.x i : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hi)
    exact (not_le_of_gt hgap)
      ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)).trans (v.log_bound hv four hk h8 i))
  exact v.impossible_of_constant fun i => (hone i).trans (hone 0).symm

/-- A sufficient threshold given entirely by integer operations. -/
theorem sidon_pure_powers_from (four : FourTermEquation.Statement) {k : ℕ}
    (hk : 2 * heightConstant + 9 ≤ k) : IsSidon (fun n => (n + 1)^k) := by
  apply sidon_pure_powers four (by omega) (by omega)
  have h : (2 : ℝ) * heightConstant + 9 ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  nlinarith [mul_pos hkpos (show 0 < Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

end Sidon324
