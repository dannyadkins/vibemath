import LineSampling
import LineUnitDegree
import LineDeterminant

namespace FermatOrbitBounds

open NumberField Module Polynomial FermatLineDeterminant
open AbcInequalityRelative.AbcStatement AbcInequalityRelative.Arithmetic.ConstantSlope

variable {K : Type} [Field K] [NumberField K]

/-- The sum counts all complex embeddings of the actual point field. -/
noncomputable def orbitHeight (x : K) : ℝ :=
  ∑ σ : K →+* ℂ, Real.log (box (σ x))

theorem orbitHeight_nonneg (x : K) : 0 ≤ orbitHeight x :=
  Finset.sum_nonneg fun _ _ => Real.log_nonneg (le_max_left ..)

private theorem columns {d : ℕ} (hd : 0 < d) :
    (d:ℝ)^2/4-d ≤ 2*(∑ j : Fin d, if j.val < (d+1)/2 then (j.val:ℝ) else 0) := by
  let k := (d+1)/2
  have hk : k ≤ d := by dsimp [k]; omega
  have hk₁ : 1 ≤ k := by dsimp [k]; omega
  have ranges : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have sum : (∑ j : Fin d, if j.val < k then (j.val:ℝ) else 0) =
      ((∑ i ∈ Finset.range k, i : ℕ):ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (j:ℝ) else 0) d,
      ← Finset.sum_filter,ranges,Nat.cast_sum]
  change _ ≤ 2*(∑ j : Fin d, if j.val < k then (j.val:ℝ) else 0)
  rw [sum]
  have ident := congrArg (fun i : ℕ => (i:ℝ)) (Finset.sum_range_id_mul_two k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk₁,Nat.cast_one,Nat.cast_ofNat] at ident
  have hdk : (d:ℝ) ≤ 2*k := by exact_mod_cast (show d ≤ 2*k by dsimp [k]; omega)
  have hkd : (k:ℝ) ≤ d := by exact_mod_cast hk
  nlinarith only [ident,hkd,mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) d) hdk]

/-- Discriminant of the maximal order with the quadratic determinant saving.
The error is linear in the degree times its logarithm. -/
theorem orbit_discriminant (b : PowerBasis ℚ K) (hb : IsIntegral ℤ b.gen) :
    Real.log |(discr K:ℝ)| + ((finrank ℚ K:ℝ)^2/4)*Real.log 2 ≤
      2*(finrank ℚ K:ℝ)*orbitHeight b.gen +
      (finrank ℚ K:ℝ)*(2*Real.log (finrank ℚ K)+Real.log 2) := by
  classical
  let r := RingHom.equivRatAlgHom K ℂ
  let e := ((integralBasis K).indexEquiv b.basis).symm.trans ((equivReindex K).symm.trans r)
  let x (i : Fin b.dim) := (e i) b.gen
  let k := (b.dim+1)/2
  let S := ∑ j : Fin b.dim, if j.val < k then j.val else 0
  have hd : 0 < b.dim := b.finrank ▸ finrank_pos
  have pd : (0:ℝ) < b.dim := by exact_mod_cast hd
  have index : |(discr K:ℝ)| ≤ ‖(Matrix.vandermonde x).det‖^2 := by
    obtain ⟨z,hz,eqn⟩ := FermatLineIndex.integral_power_discriminant b hb
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b.basis e
    rw [Algebra.embeddingsMatrixReindex_eq_vandermonde,Matrix.det_transpose,eqn] at h
    have norms := congrArg norm h
    change ‖algebraMap ℚ ℂ ((z:ℚ)^2*(discr K:ℚ))‖ = ‖(Matrix.vandermonde x).det^2‖ at norms
    simp only [map_mul,map_pow,norm_mul,norm_pow] at norms
    have hc (a : ℤ) : ‖algebraMap ℚ ℂ (a:ℚ)‖ = |(a:ℝ)| := by simp
    rw [hc,hc] at norms
    rw [← norms]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by exact_mod_cast Int.one_le_abs hz))
  have vand := line_vandermonde_bound (k := k) (by dsimp [k]; omega) x
  have dpos : 0 < |(discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have vpos : 0 < ‖(Matrix.vandermonde x).det‖ := by
    by_contra! h
    have := le_antisymm h (norm_nonneg _)
    rw [this] at index
    linarith
  have pF : (0:ℝ) < b.dim.factorial := by exact_mod_cast Nat.factorial_pos _
  have pbox (i) : 0 < box (x i) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have pl := Finset.prod_pos (s := Finset.univ) fun i _ => pbox i
  have vb := Real.log_le_log (mul_pos vpos (pow_pos (by norm_num : (0:ℝ)<2) S)) vand
  have di := Real.log_le_log dpos index
  rw [Real.log_pow] at di
  norm_num1 at di
  rw [Real.log_mul vpos.ne' (pow_pos (by norm_num : (0:ℝ)<2) S).ne',
    Real.log_mul pF.ne' (pow_pos pl _).ne',Real.log_pow,Real.log_pow,
    Real.log_prod (fun i _ => (pbox i).ne'),Nat.cast_sub hd,Nat.cast_one] at vb
  have boxes : (∑ i, Real.log (box (x i))) = orbitHeight b.gen :=
    Fintype.sum_equiv (e.trans r.symm) _ _ fun _ => rfl
  rw [boxes] at vb
  have fbound : Real.log (b.dim.factorial:ℝ) ≤ (b.dim:ℝ)*Real.log b.dim := by
    rw [← Real.log_pow]
    apply Real.log_le_log pF
    exact_mod_cast Nat.factorial_le_pow b.dim
  have col : (b.dim:ℝ)^2/4-b.dim ≤ 2*(S:ℝ) := by simpa [S,k] using columns hd
  rw [b.finrank]
  nlinarith only [di,vb,orbitHeight_nonneg b.gen,fbound,
    mul_le_mul_of_nonneg_right col (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- The unit-height inequality controls the very same sum used in the
discriminant estimate. The Fermat equation supplies both units. -/
theorem orbit_unit_height {n : ℕ} (hn : 1 < n) (hp : (n+1).Prime)
    (A B : ℝ) (C E : ℕ) (abc : AllFieldsAt A B C E) (x : 𝓞 K)
    (hx : (x:K) ≠ 0) (hy : 1-(x:K) ≠ 0)
    (eqn : (x:K)^(n+1)+(1-(x:K))^(n+1)=1) :
    ((n:ℝ)+1)*orbitHeight (x:K) ≤ B*Real.log |(discr K:ℝ)| +
      (finrank ℚ K:ℝ)*(Real.log 2 + C*(1+Real.log (finrank ℚ K))^E) := by
  classical
  have eq' : x^(n+1)+(1-x)^(n+1)=1 := by exact_mod_cast eqn
  have u := FermatLineUnitDegree.unit_of_line hp (by omega) x (by exact_mod_cast hx) eq'
  have v := FermatLineUnitDegree.unit_of_line hp (by omega) (1-x) (by exact_mod_cast hy)
    (by simpa only [sub_sub_cancel] using (add_comm ..).trans eq')
  have xu : ((u.unit : 𝓞 K) : K) = (x:K) := congrArg (algebraMap (𝓞 K) K) u.unit_spec
  have yv : ((v.unit : 𝓞 K) : K) = 1-(x:K) := by
    simpa only [map_sub,map_one] using congrArg (algebraMap (𝓞 K) K) v.unit_spec
  have point := FermatLineUnitDegree.unit_power_height A B C E (n+1) abc u.unit v.unit
    (by rwa [xu,yv])
  rw [xu,Nat.cast_succ] at point
  have arch := FermatLineIndex.arch_le_height (x:K)
  have ps (σ : K →+* ℂ) : 0 < max ‖σ (x:K)‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have ha := Real.log_le_log (Finset.prod_pos (s := Finset.univ) fun σ _ => ps σ) arch
  rw [Real.log_prod (fun σ _ => (ps σ).ne'),← Height.logHeight₁_eq_log_mulHeight₁] at ha
  have loc (σ : K →+* ℂ) := FermatLineSampling.coordinate_log_bound n (σ (x:K)) (by
    simpa only [map_add,map_sub,map_pow,map_one] using congrArg σ eqn)
  have total := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => loc σ)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at total
  have card : Fintype.card (K →+* ℂ) = finrank ℚ K := by
    rw [Fintype.card_congr (RingHom.equivRatAlgHom K ℂ),AlgHom.card]
  rw [card] at total
  simp_rw [max_comm ‖_‖ 1] at ha
  change ((n:ℝ)+1)*orbitHeight (x:K) ≤ _ at total
  rw [absoluteLogHeight] at point
  have pd : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have scaled := mul_le_mul_of_nonneg_right point pd.le
  field_simp at scaled
  nlinarith only [scaled,total,mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ n+1),pd]

/-- The conjugate sum is the sum over roots, with their polynomial
multiplicities. Characteristic zero makes the minimal polynomial separable. -/
theorem orbitHeight_eq_roots (b : PowerBasis ℚ K) (x : 𝓞 K) (gen : b.gen = (x:K)) :
    orbitHeight b.gen = (((minpoly ℤ x).map (Int.castRingHom ℂ)).roots.map
      (fun z => Real.log (box z))).sum := by
  classical
  let g := minpoly ℚ b.gen
  have shape : g.aroots ℂ = ((minpoly ℤ x).map (Int.castRingHom ℂ)).roots := by
    dsimp only [g,aroots_def]
    rw [gen, ← show algebraMap (𝓞 K) K x = (x:K) by rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (show IsIntegral ℤ x from Algebra.IsIntegral.isIntegral x),
      Polynomial.map_map]
    rfl
  rw [← shape]
  let r := RingHom.equivRatAlgHom K ℂ
  let h (z : ℂ) := Real.log (box z)
  have distinct : (g.aroots ℂ).Nodup :=
    nodup_roots ((separable_map _).mpr (Algebra.IsSeparable.isSeparable ℚ b.gen))
  calc
    _ = ∑ σ : K →ₐ[ℚ] ℂ, h (σ b.gen) := Fintype.sum_equiv r _ _ fun _ => rfl
    _ = ∑ z : {z : ℂ // z ∈ g.aroots ℂ}, h z.val :=
      Fintype.sum_equiv b.liftEquiv' _ _ fun _ => rfl
    _ = _ := by
      rw [Finset.sum_mem_multiset,Finset.sum_eq_multiset_sum,Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr distinct]
      exact fun _ => rfl

/-- The full root list bounds the height of the collection of distinct
point fields, even when the section has repeated factors. -/
theorem total_orbit_height {I : Type} [Fintype I] {n : ℕ} (hn : 1 < n) (hp : (n+1).Prime)
    (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (b : ∀ i, PowerBasis ℚ (L i)) (x : ∀ i, 𝓞 (L i)) (gen : ∀ i, (b i).gen = (x i:L i))
    (e : I → ℕ) (he : ∀ i, e i ≠ 0)
    (fac : FermatCriticalSpecialization.sectionPoly n =
      C ((n:ℤ)+1)*(∏ i, minpoly ℤ (x i)^(e i))) :
    n*(∑ i, orbitHeight (b i).gen) ≤ (n+1)*FermatCriticalPrimeWeight.circleSum n +
      (2*n+1)*Real.log (2*(n:ℝ)+3) + n*Real.log 6 := by
  classical
  let f (i : I) := (minpoly ℤ (x i)).map (Int.castRingHom ℂ)
  have mon (i : I) : (f i).Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) (x i))).map _
  have eqn := congrArg (Polynomial.map (Int.castRingHom ℂ)) fac
  have sf : FermatCriticalSpecialization.sectionPoly (R := ℂ) n = C ((n:ℂ)+1)*(∏ i, (f i)^(e i)) := by
    simpa [f,FermatCriticalSpecialization.sectionPoly,Polynomial.map_prod] using eqn
  have nonzero : (∏ i, (f i)^(e i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun i _ => pow_ne_zero _ (mon i).ne_zero
  let h (z : ℂ) := Real.log (box z)
  have powHeight (M : Multiset ℂ) (k : ℕ) : ((k • M).map h).sum = (k:ℝ)*(M.map h).sum := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih,Nat.cast_succ]; ring
  have sumRoots : (((FermatCriticalSpecialization.sectionPoly (R := ℂ) n).roots).map h).sum =
      ∑ i, (e i:ℝ)*orbitHeight (b i).gen := by
    rw [sf,roots_C_mul _ (by exact_mod_cast (Nat.succ_ne_zero n) : (n:ℂ)+1 ≠ 0),
      roots_prod _ _ nonzero,Multiset.map_bind,Multiset.sum_bind]
    change (∑ i, (((f i)^(e i)).roots.map h).sum) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [roots_pow,powHeight,orbitHeight_eq_roots (b i) (x i) (gen i)]
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    le_mul_of_one_le_left (orbitHeight_nonneg (b i).gen)
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (he i)) : 1 ≤ (e i:ℝ))
  rw [← sumRoots] at lower
  exact (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n)).trans
    (FermatLineSampling.actual_section_budget hn hp)

#print axioms total_orbit_height
#print axioms orbitHeight_eq_roots
#print axioms orbit_unit_height
#print axioms orbit_discriminant
end FermatOrbitBounds
