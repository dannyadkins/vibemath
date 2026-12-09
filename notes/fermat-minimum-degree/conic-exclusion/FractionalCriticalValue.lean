import CriticalValueBound
import FractionalPlace

namespace FermatFractionalCriticalValue
open scoped Classical
open NumberField Module Polynomial IsDedekindDomain Height FermatCriticalPrimeWeight
open AbcInequalityRelative.AbcStatement AbcInequalityRelative.Arithmetic.ConstantSlope

variable {K : Type} [Field K] [NumberField K]

/-- A partial sum of the nonarchimedean height over any finite set of prime ideals. -/
theorem finite_height (x : K) (hx : x≠0) (T : Finset (Place K)) :
    (∑ v ∈ T, Real.posLog (FinitePlace.mk v x)) ≤ logHeight₁ x := by
  classical
  let e := FinitePlace.equivHeightOneSpectrum (K := K)
  let f (w : FinitePlace K) := Real.posLog (w x)
  have hf : (Function.support f).Finite :=
    (FinitePlace.hasFiniteMulSupport hx).subset fun w hw eq => hw (by simp [f,eq])
  let U := hf.toFinset ∪ T.image e.symm
  have incl : T.image e.symm ⊆ U := Finset.subset_union_right
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := f) incl
    (fun w _ _ => Real.posLog_nonneg)
  have all : ∑ᶠ w, f w = ∑ w ∈ U, f w := finsum_eq_sum_of_support_subset _ (fun w hw =>
    Finset.mem_union_left _ (hf.mem_toFinset.mpr hw))
  rw [NumberField.logHeight₁_eq]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  change _ ≤ ∑ᶠ w, f w
  rw [all]
  simp only [Finset.sum_image e.symm.injective.injOn] at bound
  simpa only [f,e,FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.mk_apply] using bound

/-- Away from the denominator the multiplicity of an integral numerator is
paid for by the height of the fraction itself. -/
theorem restricted_norm (z c : 𝓞 K) (hz : z≠0) (hc : c≠0) (T : Finset (Place K))
    (clean : ∀ v ∈ T, c ∉ v.asIdeal) :
    (∑ v ∈ T, (order z v : ℝ)*weight v) ≤ logHeight₁ ((z:K)/c) := by
  have localBound (v : Place K) (hv : v ∈ T) :
      (order z v : ℝ)*weight v ≤ Real.posLog (FinitePlace.mk v ((c:K)/z)) := by
    let w := FinitePlace.mk v
    have cu : w (c:K)=1 := (FinitePlace.norm_eq_one_iff_notMem K v c).mpr (clean v hv)
    have val := FinitePlace.apply_mul_absNorm_pow_eq_one w hz
    rw [show w.maximalIdeal=v from FinitePlace.maximalIdeal_mk _, ← order_eq_multiplicity hz] at val
    have eqn : w ((c:K)/z) = (v.asIdeal.absNorm:ℝ)^order z v := by
      rw [map_div₀,cu,div_eq_iff (FinitePlace.pos_iff.mpr (show (z:K)≠0 by exact_mod_cast hz)).ne']
      simpa [mul_comm] using val.symm
    change _ ≤ Real.posLog (w _)
    rw [eqn,Real.posLog_pow,Real.log_of_nat_eq_posLog]
    rfl
  have bound := finite_height ((c:K)/z) (div_ne_zero (by exact_mod_cast hc) (by exact_mod_cast hz)) T
  have eqn : logHeight₁ ((c:K)/z)=logHeight₁ ((z:K)/c) := by rw [← inv_div,logHeight₁_inv]
  rw [eqn] at bound
  exact (Finset.sum_le_sum localBound).trans bound

noncomputable def fieldPrimes (x : K) (hx : x ≠ 0) : Finset (Place K) := by
  classical
  exact (FinitePlace.hasFiniteMulSupport hx).toFinset.image FinitePlace.maximalIdeal

theorem mem_fieldPrimes (x : K) (hx : x≠0) (v : Place K) :
    v ∈ fieldPrimes x hx ↔ v.valuation K x ≠ 1 := by
  classical
  have value : FinitePlace.mk v x=1 ↔ v.valuation K x=1 := by
    rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',NNReal.coe_eq_one]
    exact WithZeroMulInt.toNNReal_eq_one_iff _ _ (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'
  refine Iff.trans ?_ (not_congr value)
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
    rw [← e,FinitePlace.mk_maximalIdeal]
    exact (FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mp hw
  · intro h
    exact Finset.mem_image.mpr ⟨FinitePlace.mk v,(FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr h,
      FinitePlace.maximalIdeal_mk v⟩

theorem field_mass_le_height (x : K) (hx : x≠0) : mass (fieldPrimes x hx) ≤ 2*logHeight₁ x := by
  classical
  let S := fieldPrimes x hx
  have localLe (v : Place K) (hv : v ∈ S) : weight v ≤
      Real.posLog (FinitePlace.mk v x) + Real.posLog (FinitePlace.mk v x⁻¹) := by
    let m := (v.valuation K x).log
    have nz : v.valuation K x≠0 := (_root_.map_ne_zero _).mpr hx
    have mn : m ≠ 0 := by
      intro e
      apply (mem_fieldPrimes x hx v).mp hv
      rw [← WithZero.exp_log nz,show (v.valuation K x).log=0 from e,WithZero.exp_zero]
    have size : (1:ℝ) ≤ |(m:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |m| by rcases lt_or_gt_of_ne mn with h|h <;> simp [abs_of_neg,abs_of_pos,h] <;> omega)
    have wpos : 0≤weight v := Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
    have vv : FinitePlace.mk v x=(v.asIdeal.absNorm:ℝ)^m := by
      rw [FinitePlace.mk_apply,FinitePlace.norm_embedding',WithZeroMulInt.toNNReal_neg_apply _ nz,NNReal.coe_zpow]
      rfl
    rw [map_inv₀,← Real.abs_log_eq_posLog_add_posLog_inv,vv,Real.log_zpow,abs_mul,
      abs_of_nonneg (show 0≤Real.log (v.asIdeal.absNorm:ℝ) from wpos)]
    exact le_mul_of_one_le_left wpos size
  have a := Finset.sum_le_sum localLe
  rw [Finset.sum_add_distrib] at a
  have out := a.trans (add_le_add (finite_height x hx S) (finite_height x⁻¹ (inv_ne_zero hx) S))
  simpa only [mass,S,logHeight₁_inv,two_mul] using out

/-- First-order zeros outside the exceptional primes. The finite-place
multiplicities are bounded using the original value z/c. -/
private theorem truncated (z c : 𝓞 K) (hz : z≠0) (hc : c≠0) (bad : Finset (Place K))
    (den : ∀ v : Place K, c ∈ v.asIdeal → v ∈ bad) :
    2*mass (primes z hz \ bad) ≤ logHeight₁ ((z:K)/c)+mass (simplePrimes z hz bad) := by
  classical
  let T := primes z hz \ bad
  have point (v : Place K) (h : v ∈ T) : 2*weight v ≤
      (order z v:ℝ)*weight v + (if order z v=1 then weight v else 0) := by
    have pos := Nat.pos_of_ne_zero ((order_ne_zero hz v).mpr (Finset.mem_sdiff.mp h).1)
    by_cases one : order z v=1
    · simp [one,two_mul]
    · have two : (2:ℝ) ≤ order z v := by exact_mod_cast (show 2 ≤ order z v by omega)
      simpa [one] using mul_le_mul_of_nonneg_right two (weight_nonneg v)
  have sum := Finset.sum_le_sum point
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter] at sum
  have eqn : T.filter (fun v => order z v=1) = simplePrimes z hz bad := by
    ext v; simp [T,simplePrimes,and_assoc]
  rw [eqn] at sum
  exact sum.trans (add_le_add (restricted_norm z c hz hc T
    (fun v hv h => (Finset.mem_sdiff.mp hv).2 (den v h))) le_rfl)

/-- An all-fields abc input at the true fractional critical value.
Only prime support is charged at the primes of the denominator. -/
theorem value_bound (w : K) (hw : w≠0) (z c : 𝓞 K) (hz : z≠0) (hc : c≠0)
    (value : w-1=(z:K)/c) (bad : Finset (Place K)) (den : ∀ v : Place K, c ∈ v.asIdeal → v ∈ bad)
    (A B : ℝ) (C E : ℕ) (pos : 0 ≤ A) (abc : AllFieldsAt A B C E) :
    let d : ℝ := finrank ℚ K
    (2-A)*d*absoluteLogHeight w -
      A*(2*mass bad+2*mass (fieldPrimes w hw)+d*Real.log 2) -
      2*d*(B*(Real.log |(discr K:ℝ)|/d)+C*(1+Real.log d)^E) ≤
      A*mass (simplePrimes z hz bad) := by
  classical
  let d : ℝ := finrank ℚ K
  have hd : 0<d := by dsimp [d]; exact_mod_cast (finrank_pos : 0<finrank ℚ K)
  have nz : (z:K)/c≠0 := div_ne_zero (by exact_mod_cast hz) (by exact_mod_cast hc)
  have nw : w≠1 := sub_ne_zero.mp (value ▸ nz)
  let T := primes z hz \ bad
  let U := (fieldPrimes w hw ∪ bad) ∪ T
  have cover (v : Place K) (hv : v ∉ U) :
      ¬(v.valuation K w ≠ 1 ∨ v.valuation K (w-1) ≠ 1) := by
    have nmem : (v ∉ fieldPrimes w hw ∧ v ∉ bad) ∧ v ∉ T := by simpa only [U,Finset.mem_union,not_or] using hv
    have wu := not_not.mp (mt (mem_fieldPrimes w hw v).mpr nmem.1.1)
    have zu : z ∉ v.asIdeal := fun e => nmem.2 (Finset.mem_sdiff.mpr ⟨(mem_primes hz v).mpr e,nmem.1.2⟩)
    have cu : c ∉ v.asIdeal := fun e => nmem.1.2 (den v e)
    rw [value,map_div₀,v.valuation_of_algebraMap,v.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff.mpr zu,HeightOneSpectrum.intValuation_eq_one_iff.mpr cu,wu]
    simp
  have radical : logarithmicRadical w*d ≤ mass (fieldPrimes w hw)+mass bad+mass T := by
    let f (v : Place K) := ∑ᶠ (_ : v.valuation K w ≠ 1 ∨ v.valuation K (w-1) ≠ 1), weight v
    change (∑ᶠ v, f v)/d*d ≤ _
    rw [div_mul_cancel₀ _ hd.ne',finsum_eq_sum_of_support_subset _ (s := U) (by
      intro v h; by_contra hn; exact h (by simp [f,cover v hn]))]
    apply le_trans _ ((mass_union_le (fieldPrimes w hw ∪ bad) T).trans (add_le_add (mass_union_le _ _) le_rfl))
    apply Finset.sum_le_sum
    intro v _
    by_cases e : v.valuation K w≠1 ∨ v.valuation K (w-1)≠1
    · simp [f,e]
    · simpa [f,e] using weight_nonneg v
  have hdiff : logHeight₁ ((z:K)/c) ≤ d*(absoluteLogHeight w+Real.log 2) := by
    have hh := logHeight₁_sub_le w 1
    rw [value,logHeight₁_one,add_zero,NumberField.totalWeight_eq_finrank] at hh
    apply hh.trans
    change d*Real.log 2+logHeight₁ w ≤ d*(logHeight₁ w/d+Real.log 2)
    rw [mul_add,mul_div_cancel₀ _ hd.ne',add_comm]
  have zz := truncated z c hz hc bad den
  change 2*mass T ≤ _ at zz
  have raw : 2*(logarithmicRadical w*d) ≤ mass (simplePrimes z hz bad)+
      2*mass bad+2*mass (fieldPrimes w hw)+d*(absoluteLogHeight w+Real.log 2) := by
    linarith only [radical,hdiff,zz]
  have aa := mul_le_mul_of_nonneg_left raw pos
  have input := mul_le_mul_of_nonneg_right (abc K w hw nw) hd.le
  dsimp only [d] at *
  linarith only [aa,input]

/-- The true critical values can be fractional at both the coordinate and value levels.
All field discriminants on the right belong to the original polynomial. -/
theorem fractional_critical_bound {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (b : ∀ i, 𝓞 (K i)) (H F : ℤ[X]) (hd : 0<F.natDegree) (s : ℤ)
    (gen : ∀ i, Algebra.adjoin ℚ {(b i:K i)}=⊤) (root : ∀ i, aeval (b i) H=0)
    (distinct : Function.Injective (fun i => minpoly ℤ (b i)))
    (critical : ∀ i, aeval (b i) (F.derivative.scaleRoots s)=0)
    (w : ∀ i, K i) (hw : ∀ i, w i≠0) (c : ∀ i, 𝓞 (K i)) (hc : ∀ i, c i≠0)
    (nz : ∀ i, aeval (b i) (F.scaleRoots s)≠0)
    (value : ∀ i, w i-1=(aeval (b i) (F.scaleRoots s):K i)/c i)
    (bad : ∀ i, Finset (Place (K i)))
    (outside : ∀ i (P : Place (K i)), P ∉ bad i →
      c i ∉ P.asIdeal ∧ (s:𝓞 (K i)) ∉ P.asIdeal ∧ (F.leadingCoeff:𝓞 (K i)) ∉ P.asIdeal ∧
      aeval (b i) H.derivative ∉ P.asIdeal)
    (A B : ℝ) (C E : ℕ) (pos : 0≤A) (abc : AllFieldsAt A B C E) :
    let d (i : ι) : ℝ := finrank ℚ (K i)
    (∑ i, ((2-A)*d i*absoluteLogHeight (w i) -
      A*(2*mass (bad i)+2*mass (fieldPrimes (w i) (hw i))+d i*Real.log 2) -
      2*d i*(B*(Real.log |(discr (K i):ℝ)|/d i)+C*(1+Real.log (d i))^E))) ≤
      A*Real.log ((∏ j : FermatNonmonicContact.orbits F, (discr (AdjoinRoot j.val)).natAbs : ℕ):ℝ) := by
  classical
  let S i := simplePrimes _ (nz i) (bad i)
  have info (i) (P : Place (K i)) (h : P ∈ S i) := Finset.mem_filter.mp h
  have good (i) (P : Place (K i)) (h : P ∈ S i) := outside i P (info i P h).2.1
  have cert := FermatFractionalPlace.fractional_places_dvd K b H F hd s gen root distinct S
    (fun i P h => (good i P h).2.2.2)
    (fun i P h => ⟨(good i P h).2.1,(good i P h).2.2.1⟩) (fun i P h => by
      refine ⟨(mem_primes (nz i) P).mp (info i P h).1,?_,by rw [critical]; exact P.asIdeal.zero_mem⟩
      intro hin
      have val := (mem_pow_iff_le_order (nz i) P 2).mp hin
      rw [(info i P h).2.2] at val; omega)
  have upper := FermatCriticalValueBound.mass_le_discriminant K S F cert
  have single (i) := value_bound (w i) (hw i) _ (c i) (nz i) (hc i) (value i) (bad i)
    (fun P h => by_contra fun e => (outside i P e).1 h) A B C E pos abc
  refine (Finset.sum_le_sum (fun i _ => single i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left upper pos

#print axioms fractional_critical_bound
#print axioms value_bound
#print axioms restricted_norm
end FermatFractionalCriticalValue
