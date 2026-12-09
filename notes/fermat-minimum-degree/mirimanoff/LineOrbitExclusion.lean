import OrbitConcentration

namespace FermatLineOrbitExclusion

open NumberField Module Polynomial Filter FermatOrbitBounds FermatCriticalPrimeWeight
open FermatCriticalSpecialization AbcInequalityRelative.Arithmetic.ConstantSlope

/-- Uniformly over the full factorization into actual orbit fields, at most
one factor has degree at least one fifth of the degree of the section. -/
theorem eventual_large_factor_unique (abc : AbcInequalityRelative.Statement) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime → ∀ (I : Type) [Fintype I] (L : I → Type)
      [∀ i, Field (L i)] [∀ i, NumberField (L i)] (b : ∀ i, PowerBasis ℚ (L i))
      (x : ∀ i, 𝓞 (L i)) (e : I → ℕ),
      (∀ i, (b i).gen = (x i:L i)) → (∀ i, e i ≠ 0) →
      sectionPoly n = C ((n:ℤ)+1)*(∏ i, minpoly ℤ (x i)^(e i)) →
      (∀ i, (x i:L i)^(n+1)+(1-(x i:L i))^(n+1)=1) →
      (∑ i, finrank ℚ (L i)) ≤ n →
      ∀ a j, n ≤ 5*finrank ℚ (L a) → n ≤ 5*finrank ℚ (L j) → a = j := by
  classical
  obtain ⟨C₀,E,unitBound⟩ : ∃ C₀ E, AllFieldsAt (9/4) (9/4) C₀ E := by
    rw [show (9/4:ℝ) = 2+1/(3+1) by norm_num]
    exact ⟨_,_,abc.2.1 3⟩
  filter_upwards [FermatLineFieldDiscriminant.eventual_point_field_discriminants abc (99/100) (by norm_num),
    eventually_polylog_le 100 (by norm_num) 1 (1/12000000) (by norm_num),
    eventually_polylog_le C₀ (Nat.cast_nonneg C₀) E (1/12000000) (by norm_num),eventually_gt_atTop 1]
    with n lower logs error hn
  intro hp I _ L _ _ b x e gen he fac line degrees
  let N : ℝ := n
  let H := circleSum n
  let d (i : I) : ℝ := finrank ℚ (L i)
  let l (i : I) := orbitHeight (b i).gen
  let D (i : I) := Real.log |(discr (L i):ℝ)|
  have Npos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < n)
  have N₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ n)
  have lowH : N ≤ 6*H := circleSum_lower hn
  have highH : 2*H ≤ N*Real.log 2 := FermatLineSampling.even_circle_upper (by omega)
    (Nat.even_iff.mpr (by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega))
  have Hpos : 0 < H := by linarith
  have dn (i : I) : 0 ≤ d i := Nat.cast_nonneg _
  have ln (i : I) : 0 ≤ l i := orbitHeight_nonneg _
  have Dn (i : I) : 0 ≤ D i := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero (L i)))
  have deg : (∑ i, d i) ≤ N := by dsimp only [d,N]; exact_mod_cast degrees
  have dmax (i : I) : d i ≤ N := (Finset.single_le_sum (fun j _ => dn j) (Finset.mem_univ i)).trans deg
  have d₁ (i : I) : 1 ≤ d i := by dsimp only [d]; exact_mod_cast (Nat.succ_le_of_lt (finrank_pos : 0 < finrank ℚ (L i)))
  have logN := Real.log_nonneg N₁
  have logd (i : I) := Real.log_le_log (lt_of_lt_of_le zero_lt_one (d₁ i)) (dmax i)
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
  have log6 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
  change 100*(1+Real.log N)^1 ≤ (1/12000000)*N at logs
  rw [pow_one] at logs
  change (C₀:ℝ)*(1+Real.log N)^E ≤ 1/12000000*N at error
  have errUnit (i : I) : Real.log 2 + C₀*(1+Real.log (d i))^E ≤ 1/1000000*H := by
    have base := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (d i) by linarith [Real.log_nonneg (d₁ i)])
      (show 1+Real.log (d i) ≤ 1+Real.log N by linarith only [logd i]) E
    linarith only [mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (α := ℝ) C₀),log2,error,logs,logN,lowH]
  have errD (i : I) : 2*Real.log (d i)+Real.log 2 ≤ 1/1000000*H := by
    linarith only [logd i,log2,logs,lowH,logN]
  have ts : (∑ i, d i/N) ≤ 1 := by rw [← Finset.sum_div,div_le_one Npos]; exact deg
  have us : (∑ i, l i/H) ≤ 1+1/1000000 := by
    rw [← Finset.sum_div,div_le_iff₀ Hpos]
    have h := total_orbit_height hn hp L b x gen e he fac
    change N*(∑ i, l i) ≤ (N+1)*H+(2*N+1)*Real.log (2*N+3)+N*Real.log 6 at h
    have logbound := Real.log_le_log (by positivity : 0 < 2*N+3) (show 2*N+3 ≤ 5*N by linarith)
    rw [Real.log_mul (by norm_num) Npos.ne'] at logbound
    have lg := Real.log_nonneg (show 1 ≤ 2*N+3 by linarith)
    have hh : H ≤ N := by nlinarith only [highH,mul_le_mul_of_nonneg_left log2 Npos.le,Npos.le]
    have small : 1+3*(4+Real.log N)+5 ≤ 1/1000000*H := by linarith only [logs,logN,lowH]
    apply le_of_mul_le_mul_left (a := N) _ Npos
    nlinarith only [h,hh,mul_le_mul_of_nonneg_right (show 2*N+1 ≤ 3*N by linarith) lg,
      mul_le_mul_of_nonneg_left (show Real.log (2*N+3) ≤ 4+Real.log N by linarith) Npos.le,
      mul_le_mul_of_nonneg_left log6 Npos.le,mul_le_mul_of_nonneg_left small Npos.le]
  have mass := @lower I _ L _ _ x e he fac
  have nz (i : I) (_ : i ∈ Finset.univ) : ((discr (L i)).natAbs:ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (L i))
  rw [Nat.cast_prod,Real.log_prod nz] at mass
  simp only [Nat.cast_natAbs,Int.cast_abs] at mass
  have Ds : 99/100 ≤ ∑ i, D i/(N*H) := by
    rw [← Finset.sum_div,le_div_iff₀ (mul_pos Npos Hpos)]
    exact mass
  have Di (i : I) : D i/(N*H)+(d i/N)^2/2 ≤ 2*(d i/N)*(l i/H)+(1/1000000)*(d i/N) := by
    have h := orbit_discriminant (b i) (gen i ▸ (x i).property)
    change D i+(d i)^2/4*Real.log 2 ≤ 2*d i*l i+d i*(2*Real.log (d i)+Real.log 2) at h
    have penalty : (d i)^2*H/(2*N) ≤ (d i)^2/4*Real.log 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left highH (sq_nonneg (d i))]
    apply le_of_mul_le_mul_right (a := N*H) _ (mul_pos Npos Hpos)
    calc
      _ = D i+(d i)^2*H/(2*N) := by field_simp
      _ ≤ 2*d i*l i + (1/1000000)*d i*H := by
        nlinarith only [penalty,h,mul_le_mul_of_nonneg_left (errD i) (dn i)]
      _ = _ := by field_simp
  have Ui (i : I) : l i/H ≤ (9/4)*(D i/(N*H))+(1/1000000)*(d i/N) := by
    have h : N*l i ≤ (9/4)*D i + d i*(1/1000000*H) := by
      by_cases cusp : (x i:L i) = 0 ∨ 1-(x i:L i)=0
      · have hl : l i = 0 := by
          rcases cusp with h|h
          · simp [l,orbitHeight,gen i,h,FermatLineDeterminant.box]
          · have hx : (x i:L i) = 1 := (sub_eq_zero.mp h).symm
            simp [l,orbitHeight,gen i,hx,FermatLineDeterminant.box]
        rw [hl,mul_zero]
        positivity [Dn i,dn i]
      · push Not at cusp
        have hu := orbit_unit_height hn hp _ _ _ _ unitBound (x i) cusp.1 cusp.2 (line i)
        rw [← gen i] at hu
        change (N+1)*l i ≤ (9/4)*D i+d i*(Real.log 2+C₀*(1+Real.log (d i))^E) at hu
        nlinarith only [hu,ln i,mul_le_mul_of_nonneg_left (errUnit i) (dn i)]
    apply le_of_mul_le_mul_right (a := N*H) _ (mul_pos Npos Hpos)
    calc
      _ = N*l i := by field_simp
      _ ≤ _ := h
      _ = _ := by field_simp
  intro a j ha hj
  apply FermatOrbitConcentration.at_most_one _ _ _ (fun i => div_nonneg (dn i) Npos.le)
    (fun i => div_nonneg (ln i) Hpos.le) ts us Ds Di Ui a j
  · apply (le_div_iff₀ Npos).mpr
    have h : N ≤ 5*d a := by dsimp only [N,d]; exact_mod_cast ha
    linarith
  · apply (le_div_iff₀ Npos).mpr
    have h : N ≤ 5*d j := by dsimp only [N,d]; exact_mod_cast hj
    linarith

#print axioms eventual_large_factor_unique
end FermatLineOrbitExclusion
