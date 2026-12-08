import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatIntegral

private theorem sum_lt_two_ordered {x y : ℝ} {n : ℕ} (hn : Odd n) (hxy : x ≤ y)
    (h : x^n + y^n = 1) : x + y < 2 := by
  by_contra! h₂
  by_cases hx : x < 0
  · have hle := pow_add_pow_le (x := (1:ℝ)) (y := -x) (by norm_num)
      (by linarith) (by obtain ⟨k,hk⟩ := hn; omega : n ≠ 0)
    rw [one_pow, hn.neg_pow] at hle
    have hlt := hn.strictMono_pow (show 1 + -x < y by linarith)
    linarith
  · have hx0 : 0 ≤ x^n := pow_nonneg (by linarith) _
    have hy : y ≤ 1 := by
      by_contra! hgt
      have h' := hn.strictMono_pow hgt
      simp only [one_pow] at h'
      linarith
    have hx1 : 1 ≤ x := by linarith
    have h1 := hn.strictMono_pow.monotone hx1
    have h2 := hn.strictMono_pow.monotone (hx1.trans hxy)
    simp only [one_pow] at h1 h2
    linarith

theorem real_interval {x y : ℝ} {n : ℕ} (hn : Odd n) (h : x^n + y^n = 1) :
    0 < x+y ∧ x+y < 2 := by
  have hneg : (-y)^n < x^n := by rw [hn.neg_pow]; linarith
  have hpos := hn.pow_lt_pow.mp hneg
  refine ⟨by linarith, ?_⟩
  rcases le_total x y with hle | hle
  · exact sum_lt_two_ordered hn hle h
  · rw [add_comm]
    exact sum_lt_two_ordered hn hle ((add_comm _ _).trans h)

private theorem strict_binomial (u : ℝ) (hu : 0 < u) {n : ℕ} (hn : 2 ≤ n) :
    1 + u^n < (1+u)^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hj : k ≠ 0 := by omega
  have h := pow_add_pow_le (x := (1:ℝ)) (y := u) (by norm_num) hu.le hj
  rw [one_pow] at h
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+u by linarith)
  rw [pow_succ, pow_succ]
  nlinarith [pow_nonneg hu.le k]

theorem only_cusps_on_real_line {x y : ℝ} {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n)
    (hs : x+y=1) (h : x^n+y^n=1) : x=0 ∨ y=0 := by
  by_contra! hne
  have nonneg (a b : ℝ) (hs' : a+b=1) (h' : a^n+b^n=1) : 0 ≤ a := by
    by_contra! ha
    have hh := strict_binomial (-a) (by linarith) hn2
    rw [hn.neg_pow, show 1 + -a = b by linarith] at hh
    linarith
  have hx := lt_of_le_of_ne (nonneg x y hs h) (Ne.symm hne.1)
  have hy := lt_of_le_of_ne (nonneg y x ((add_comm _ _).trans hs) ((add_comm _ _).trans h))
    (Ne.symm hne.2)
  have hx' := pow_lt_self_of_lt_one₀ hx (by linarith : x<1) (by omega : 1<n)
  have hy' := pow_lt_self_of_lt_one₀ hy (by linarith : y<1) (by omega : 1<n)
  linarith

open NumberField

/-- An integral affine sum excludes all torus points over a totally real field. -/
theorem totally_real_integral_sum {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {x y : K} {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n) (h : x^n+y^n=1)
    (hI : IsIntegral ℤ (x+y)) : x=0 ∨ y=0 := by
  have hs : x+y=1 := by
    by_contra hnz
    let a : 𝓞 K := ⟨x+y-1, hI.sub isIntegral_one⟩
    have ha : a ≠ 0 := by
      intro e
      have e' := congrArg (fun z : 𝓞 K => (z : K)) e
      exact hnz (sub_eq_zero.mp e')
    obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm ha
    let r := (IsTotallyReal.complexEmbedding_isReal σ).embedding
    have eqn : (r x)^n + (r y)^n = 1 := by simpa using congrArg r h
    obtain ⟨lo, hi⟩ := real_interval hn eqn
    rw [← (IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply] at hσ
    change 1 ≤ ‖((r (x+y-1) : ℝ) : ℂ)‖ at hσ
    rw [Complex.norm_real, Real.norm_eq_abs, map_sub, map_add, map_one] at hσ
    exact (not_lt_of_ge hσ) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let r := (IsTotallyReal.complexEmbedding_isReal σ).embedding
  have h0 := only_cusps_on_real_line (x := r x) (y := r y) hn hn2
    (by simpa using congrArg r hs) (by simpa using congrArg r h)
  simpa using h0

end FermatIntegral

#print axioms FermatIntegral.totally_real_integral_sum
