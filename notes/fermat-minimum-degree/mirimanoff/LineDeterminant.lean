import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace FermatLineDeterminant

open Matrix Polynomial

/-- The first k columns use even powers of the complementary coordinate. -/
noncomputable def lineMatrix {d : ℕ} (k : ℕ) (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if j.val < k then (1-x i)^(2*j.val) else x i ^ j.val

private noncomputable def shifted (k j : ℕ) : ℂ[X] :=
  if j < k then X^j * (X-2)^j else X^j

private noncomputable def translation (k j : ℕ) : ℂ[X] :=
  if j < k then (X+1)^j else X^j

private theorem translated_degree (k j : ℕ) : (translation k j).natDegree = j := by
  unfold translation
  split <;> simp

private theorem translated_monic (k j : ℕ) : (translation k j).Monic := by
  unfold translation
  split
  · apply Monic.pow
    monicity
  · exact monic_X_pow _

private theorem shifted_degree {d k : ℕ} (hk : 2*k ≤ d+1) (j : Fin d) :
    (shifted k j.val).natDegree < d := by
  unfold shifted
  split_ifs with hj
  · have bound := natDegree_mul_le (p := (X^j.val : ℂ[X])) (q := (X-2)^j.val)
    have deg : ((X : ℂ[X])-2).natDegree = 1 := by compute_degree!
    simp [deg] at bound
    omega
  · simp

/-- Exact determinant identity for any complex nodes, including coincident nodes. -/
theorem line_det {d k : ℕ} (hk : 2*k ≤ d+1) (x : Fin d → ℂ) :
    (lineMatrix k x).det = (vandermonde x).det *
      ∏ j : Fin d, (if j.val < k then (-2:ℂ)^j.val else 1) := by
  classical
  let P (j : Fin d) := shifted k j.val
  let T (j : Fin d) := translation k j.val
  let coeffs (p : Fin d → ℂ[X]) := Matrix.of fun (i j : Fin d) => (p j).coeff i.val
  let Q := Matrix.of fun (i j : Fin d) => (P j).eval (x i)
  have qeq : Q = vandermonde x * coeffs P := by
    ext i j
    change (P j).eval (x i) = _
    rw [eval_eq_sum_range' (shifted_degree hk j), ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  have mult : lineMatrix k x = Q * coeffs T := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val < k
    · let w := x i * (x i-2)
      have hw : (1-x i)^2 = w+1 := by dsimp [w]; ring
      have e : (lineMatrix k x) i j = (T j).eval w := by
        simp [lineMatrix, T, translation, hj, pow_mul, hw]
      rw [e, eval_eq_sum_range' (n := d) (by
        change (translation k j.val).natDegree < d
        rw [translated_degree]; exact j.isLt), ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro l _
      change _ = (shifted k l.val).eval (x i) * (T j).coeff l.val
      by_cases hl : l.val < k
      · simp only [shifted, ite_eq_left hl, eval_mul, eval_pow, eval_X, eval_sub, eval_ofNat]
        rw [mul_comm, ← mul_pow]
      · have hdeg : (T j).natDegree < l.val := (translated_degree k j.val).trans_lt (by omega)
        rw [coeff_eq_zero_of_natDegree_lt hdeg, zero_mul, mul_zero]
    · change _ = ∑ l : Fin d, (P l).eval (x i) * (translation k j.val).coeff l.val
      simp [lineMatrix, translation, P, shifted, hj, coeff_X_pow, ← Fin.ext_iff]
  have low : (coeffs P).IsLowerTriangular := by
    intro i j hij
    have h : i.val < j.val := hij
    change (shifted k j.val).coeff i.val = 0
    by_cases hj : j.val < k
    · simp [shifted, hj, coeff_X_pow_mul', Nat.not_le.mpr h]
    · simp [shifted, hj, coeff_X_pow, h.ne]
  have diag (j : Fin d) : coeffs P j j = if j.val < k then (-2:ℂ)^j.val else 1 := by
    change (shifted k j.val).coeff j.val = _
    by_cases hj : j.val < k
    · simp [shifted, hj, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
    · simp [shifted, hj]
  rw [mult, det_mul, qeq, det_mul, det_of_isLowerTriangular _ low,
    show (coeffs T).det = 1 from Matrix.det_matrixOfPolynomials T
      (fun j => translated_degree k j.val) (fun j => translated_monic k j.val), mul_one]
  simp_rw [diag]

noncomputable def box (x : ℂ) : ℝ := max 1 (max ‖x‖ ‖1-x‖)

private theorem row_bound {d k : ℕ} (hk : 2*k ≤ d+1) (x : Fin d → ℂ) (i j : Fin d) :
    ‖lineMatrix k x i j‖ ≤ box (x i)^(d-1) := by
  have hb : 1 ≤ box (x i) := le_max_left ..
  have bound {z : ℂ} {m : ℕ} (hz : ‖z‖ ≤ box (x i)) (hm : m ≤ d-1) :
      ‖z^m‖ ≤ box (x i)^(d-1) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hb hm)
  by_cases hj : j.val < k
  · simpa only [lineMatrix, Matrix.of_apply, ite_eq_left hj] using
      bound ((le_max_right _ _).trans (le_max_right _ _)) (by omega : 2*j.val ≤ d-1)
  · simpa only [lineMatrix, Matrix.of_apply, ite_eq_right hj] using
      bound ((le_max_left _ _).trans (le_max_right _ _)) (by omega : j.val ≤ d-1)

/-- A finite bound for the unsquared discriminant product on the nodes. The multiplier is
2 to the triangular number of the first k column indices when k ≤ d. -/
theorem line_vandermonde_bound {d k : ℕ} (hk : 2*k ≤ d+1) (x : Fin d → ℂ) :
    ‖(vandermonde x).det‖ * 2 ^ (∑ j : Fin d, if j.val < k then j.val else 0) ≤
      (d.factorial:ℝ) * (∏ i, box (x i))^(d-1) := by
  classical
  let b (i : Fin d) := box (x i)^(d-1)
  have hb (i : Fin d) : 0 < b i := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _
  let M := Matrix.of fun (i j : Fin d) => lineMatrix k x i j / (b i : ℂ)
  have hm (i j : Fin d) : NormedField.toAbsoluteValue ℂ (M i j) ≤ 1 := by
    change ‖lineMatrix k x i j / (b i : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb i), div_le_one (hb i)]
    exact row_bound hk x i j
  have hd : ‖M.det‖ ≤ (d.factorial : ℝ) := by simpa using Matrix.det_le hm
  have scale : Matrix.of (fun i j => (b i : ℂ) * M i j) = lineMatrix k x := by
    ext i j
    change (b i : ℂ) * (lineMatrix k x i j / (b i : ℂ)) = _
    rw [← mul_div_assoc, mul_comm (b i : ℂ), mul_div_cancel_right₀ _ (by exact_mod_cast (hb i).ne')]
  have orig : ‖(lineMatrix k x).det‖ ≤ (d.factorial:ℝ)*(∏ i, box (x i))^(d-1) := by
    rw [← scale, det_mul_column, norm_mul, norm_prod]
    simp only [Complex.norm_real, Real.norm_eq_abs, fun i => abs_of_pos (hb i)]
    rw [show ∏ i, b i = (∏ i, box (x i))^(d-1) by simp [b, Finset.prod_pow], mul_comm]
    exact mul_le_mul_of_nonneg_right hd (by
      apply pow_nonneg; exact Finset.prod_nonneg (fun i _ => zero_le_one.trans (le_max_left ..)))
  rw [line_det hk, norm_mul, norm_prod] at orig
  rw [← Finset.prod_pow_eq_pow_sum]
  convert orig using 2
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.val < k <;> simp [hj, norm_pow]

/-- The loss forced by a split. Here t is the smaller normalized degree, u its share of
the height budget, s the point-height slope, and c the determinant saving. -/
theorem split_ceiling {s t u c : ℝ} (hs : 1 < s) (ht : 0 < 2*s*t-1) (ht' : t ≤ 1/2)
    (hc : (s-1)/(s+1) ≤ c) (hu : s*c*t^2 ≤ (2*s*t-1)*u) :
    2*(1-t)-2*(1-2*t)*u-c*((1-t)^2+t^2) ≤ 1-(c-(s-1)/(s+1))/2 := by
  let b := (s-1)/(s+1)
  have hb : (s+1)*b = s-1 := mul_div_cancel₀ _ (by linarith : s+1 ≠ 0)
  have hb' : s*b*t^2 ≤ (2*s*t-1)*u :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) (sq_nonneg t)).trans hu
  have hh := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2*(1-2*t) by linarith)
  have pos : 0 ≤ (2*s*t-1)*(2*t-1+b*((1-t)^2+t^2)) + 2*(1-2*t)*s*b*t^2 := by
    apply nonneg_of_mul_nonneg_left (b := s+1) _ (by linarith)
    have id : ((2*s*t-1)*(2*t-1+b*((1-t)^2+t^2)) + 2*(1-2*t)*s*b*t^2)*(s+1) =
        2*((s+1)*t-1)^2 := by
      linear_combination (2*(s+1)*t*(1-t)-1)*hb
    rw [id]
    positivity
  have base : 0 ≤ 2*t-1+b*((1-t)^2+t^2)+2*(1-2*t)*u := by
    apply nonneg_of_mul_nonneg_left (b := 2*s*t-1) _ ht
    nlinarith only [hh, pos]
  have loss := mul_nonneg (show 0 ≤ c-b from sub_nonneg.mpr hc) (sq_nonneg (t-1/2))
  change _ ≤ 1-(c-b)/2
  nlinarith only [base, loss]

/-- Contradiction for the two concrete slopes 65/32 and 129/128 in the supplied
statement. The variable D is the normalized sum of the two log discriminants. -/
theorem no_two_blocks {t u D : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hu₀ : 0 ≤ u)
    (hu : (65/32:ℝ)*(3/8)*t^2 ≤ (2*(65/32)*t-1)*u)
    (upper : D ≤ 2*(1-t)-2*(1-2*t)*u-(3/8)*((1-t)^2+t^2))
    (lower : 127/129 ≤ D) : False := by
  have htu : 0 < (2*(65/32:ℝ)*t-1)*u := lt_of_lt_of_le (by positivity) hu
  have hpos : 0 < 2*(65/32:ℝ)*t-1 := pos_of_mul_pos_left htu hu₀
  have h := split_ceiling (s := 65/32) (c := 3/8) (by norm_num) hpos ht' (by norm_num) hu
  linarith only [lower, upper, h]


/-- A finite contradiction at radical slope 41/40 and discriminant slope
9/4. The two upper-bound comparisons each tolerate an additive 1/20000.
The critical-weight lower target 19/20 lies strictly below 39/41. -/
theorem no_split_with_errors {t u D : ℝ} (ht₀ : 1/5 ≤ t) (ht : t ≤ 1/2)
    (hu₀ : 0 ≤ u) (hu₂ : u ≤ 2)
    (small : (9/4)*(1/2)*t^2 ≤ (2*(9/4)*t-1)*u + 1/20000)
    (upper : D ≤ 2*(1-t)-2*(1-2*t)*u-(1/2)*((1-t)^2+t^2) + 1/20000)
    (lower : 19/20 ≤ D) : False := by
  have tsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/5) ht₀
  have margin : (1/50:ℝ) ≤ 2*(9/4)*t-1 := by
    by_contra! h
    nlinarith only [small,tsq,hu₂,mul_nonneg (sub_nonneg.mpr h.le) hu₀]
  have moved : (9/4:ℝ)*(1/2)*t^2 ≤ (2*(9/4)*t-1)*(u+1/400) := by
    linarith only [small,margin]
  have cap := split_ceiling (s := 9/4) (c := 1/2) (by norm_num) (by linarith only [margin])
    ht (by norm_num) moved
  nlinarith only [cap,upper,lower,ht₀]


/-- Three residual factors of degrees at least 11n/50 force the largest
degree proportion below 14/25. Even charging the determinant loss for
only this largest factor then contradicts a 97/100 lower bound. -/
theorem no_three_large_factors {t D : ℝ} (ht : t ≤ 14/25)
    (upper : D ≤ 2*t-t^2/2+1/20000) (lower : 97/100 ≤ D) : False := by
  have loss := mul_nonneg (sub_nonneg.mpr ht) (show (0:ℝ) ≤ 4-t-14/25 by linarith)
  nlinarith only [loss,upper,lower]

/-- Identify the squared Vandermonde with the actual polynomial discriminant.
The enumeration may include repeated roots. -/
theorem norm_discr_eq_vandermonde {d : ℕ} (hd : 0 < d) (x : Fin d → ℂ) (f : ℂ[X])
    (eqn : f = ∏ i, (X-C (x i))) : ‖f.discr‖ = ‖(vandermonde x).det‖^2 := by
  classical
  have hf : f.Monic := eqn ▸ monic_prod_X_sub_C x _
  have deg : f.natDegree = d := by simp [eqn]
  have pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (deg ▸ hd)
  have roots : f.roots = Finset.univ.val.map x := by
    rw [eqn]
    simpa only [Multiset.map_map, Function.comp_apply, Finset.prod] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map x)
  have deriv (i : Fin d) : f.derivative.eval (x i) = ∏ j ∈ Finset.univ.erase i, (x i-x j) := by
    rw [eqn, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro j _ hj
      simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ i⟩) (sub_self _)
    · simp
  have hs : f.Splits := eqn ▸ Splits.prod fun i _ => Splits.X_sub_C (x i)
  have h := resultant_eq_prod_eval f f.derivative _ (natDegree_derivative_le f) hs
  rw [resultant_deriv pos, hf.leadingCoeff, one_pow, mul_one, one_mul, roots] at h
  have hh := congrArg norm h
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hh
  rw [hh, Multiset.map_map]
  change ‖∏ i, f.derivative.eval (x i)‖ = _
  simp only [Matrix.det_vandermonde, norm_prod, deriv]
  let a (i j : Fin d) := if i < j then ‖x j-x i‖ else 1
  have row (i : Fin d) : ∏ j ∈ Finset.univ.erase i, ‖x i-x j‖ = ∏ j, a i j * a j i := by
    rw [← Finset.filter_ne', Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp [a,lt,lt.asymm,lt.ne',norm_sub_rev (x i) (x j)]
    · simp [a]
    · simp [a,gt,gt.asymm,gt.ne]
  have top (i : Fin d) : ∏ j ∈ Finset.Ioi i, ‖x j-x i‖ = ∏ j, a i j := by
    change ∏ j ∈ Finset.Ioi i, ‖x j-x i‖ = ∏ j, if i < j then ‖x j-x i‖ else 1
    rw [← Finset.prod_filter]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j
    simp
  simp_rw [row, Finset.prod_mul_distrib, top]
  rw [sq]
  congr 1
  exact Finset.prod_comm

/-- Finite discriminant upper bound for a monic complex polynomial expressed by
its full root list. Both sides include the archimedean cost of both coordinates. -/
theorem line_discriminant_bound {d k : ℕ} (hd : 0 < d) (hk : 2*k ≤ d+1)
    (x : Fin d → ℂ) (f : ℂ[X]) (eqn : f = ∏ i, (X-C (x i))) :
    ‖f.discr‖ * (2 ^ (∑ j : Fin d, if j.val < k then j.val else 0))^2 ≤
      ((d.factorial:ℝ)*(∏ i, box (x i))^(d-1))^2 := by
  rw [norm_discr_eq_vandermonde hd x f eqn, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (line_vandermonde_bound hk x) _

#print axioms line_discriminant_bound
#print axioms no_three_large_factors
#print axioms no_split_with_errors
#print axioms no_two_blocks
#print axioms line_det
#print axioms line_vandermonde_bound
#print axioms split_ceiling
end FermatLineDeterminant
