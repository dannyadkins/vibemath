import LineFieldDiscriminant

namespace FermatLargePointField

open NumberField Module Polynomial FermatCriticalSpecialization FermatCriticalPrimeWeight
open Filter UniqueFactorizationMonoid

/-- At an odd prime the divided full Fermat section exists over the integers,
is monic, and has exactly the predicted degree. -/
theorem normalized_section (n : ℕ) (hn : 1 < n) (hp : (n+1).Prime) :
    ∃ F : ℤ[X], F.Monic ∧ F.natDegree = n ∧ sectionPoly n = C ((n:ℤ)+1)*F := by
  let : Fact (n+1).Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two (by omega)
  let S := sectionPoly (R := ℤ) n
  have modq : S.map (Int.castRingHom (ZMod (n+1))) = 0 := by
    simp only [S,sectionPoly,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one, sub_pow_char, one_pow]
    ring
  have div : C ((n:ℤ)+1) ∣ S := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    have h := congrArg (fun f : (ZMod (n+1))[X] => f.coeff i) modq
    simp only [coeff_map,coeff_zero,Int.coe_castRingHom] at h
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  obtain ⟨F,fac⟩ := div
  have formula (k : ℕ) : S.coeff k =
      (if k = n+1 then 1 else 0) - (-1:ℤ)^(n+1-k)*((n+1).choose k:ℤ) -
        (if k = 0 then 1 else 0) := by
    change (X^(n+1)+(1-X)^(n+1)-1 : ℤ[X]).coeff k = _
    rw [show (1-X : ℤ[X]) = -(X+C (-1)) by simp; ring, odd.neg_pow]
    simp only [coeff_sub,coeff_add,coeff_neg,coeff_X_pow,coeff_X_add_C_pow,coeff_one]
    rw [sub_eq_add_neg (if k = n+1 then 1 else 0)]
  have divcoeff (k : ℕ) : S.coeff k = ((n:ℤ)+1)*F.coeff k := by rw [fac,coeff_C_mul]
  have bound : F.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have h := divcoeff k
    rw [formula] at h
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk'|hk'
    · subst k
      simp at h
      exact h.resolve_left (by positivity)
    · simp [Nat.choose_eq_zero_of_lt hk',show k ≠ n+1 by omega,show k ≠ 0 by omega] at h
      exact h.resolve_left (by positivity)
  have top := divcoeff n
  rw [formula] at top
  simp [Nat.choose_succ_self_right,show n ≠ 0 by omega] at top
  have one : F.coeff n = 1 := by
    apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
    simpa using top.symm
  exact ⟨F,monic_of_natDegree_le_of_coeff_eq_one _ bound one,
    natDegree_eq_of_le_of_coeff_ne_zero bound (one ▸ one_ne_zero),fac⟩

/-- A prime-exponent theorem with no supplied factorization. Some actual
closed point of the line has root discriminant greater than exp(b*n), for
every b below one sixth and all sufficiently large n = p-1. -/
theorem exponential_root_discriminant (abc : AbcInequalityRelative.Statement)
    (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1/6) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime →
      ∃ (g : ℚ[X]) (_ir : Fact (Irreducible g)), g.Monic ∧
        (AdjoinRoot.root g)^(n+1)+(1-AdjoinRoot.root g)^(n+1) = 1 ∧
        b*n < Real.log ((discr (AdjoinRoot g)).natAbs : ℝ) / finrank ℚ (AdjoinRoot g) := by
  classical
  let c := (6*b+1)/2
  have hc : c < 1 := by dsimp [c]; linarith
  have gap : 6*b < c := by dsimp [c]; linarith
  filter_upwards [FermatLineFieldDiscriminant.eventual_point_field_discriminants abc c hc,
      eventually_gt_atTop 1] with n weight hn
  intro hp
  obtain ⟨F,monic,deg,fac⟩ := normalized_section n hn hp
  let f := F.map (algebraMap ℤ ℚ)
  let T := (normalizedFactors f).toFinset
  have fm : f.Monic := monic.map _
  have props (i : T) : Irreducible i.val ∧ i.val.Monic ∧ i.val ∣ f :=
    (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  let ir (i : T) : Fact (Irreducible i.val) := ⟨(props i).1⟩
  let L (i : T) := AdjoinRoot i.val
  let : ∀ i : T, Field (L i) := fun i => @AdjoinRoot.instField _ _ i.val (ir i)
  let : ∀ i : T, NumberField (L i) := fun i => inferInstanceAs (NumberField (AdjoinRoot i.val))
  let a (i : T) := AdjoinRoot.root i.val
  have root (i : T) : aeval (a i) F = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change aeval (AdjoinRoot.root i.val) f = 0
    rw [aeval_def, Subsingleton.elim (algebraMap ℚ (AdjoinRoot i.val)) (AdjoinRoot.of i.val)]
    obtain ⟨v,hv⟩ := (props i).2.2
    rw [hv, eval₂_mul,AdjoinRoot.eval₂_root,zero_mul]
  let α (i : T) : 𝓞 (L i) := ⟨a i,F,monic,root i⟩
  have minp (i : T) : (minpoly ℤ (α i)).map (algebraMap ℤ ℚ) = i.val := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ (L i) (Algebra.IsIntegral.isIntegral (α i))]
    change minpoly ℚ (AdjoinRoot.root i.val) = i.val
    have canonical := AdjoinRoot.minpoly_root (props i).1.ne_zero
    rw [(props i).2.1.leadingCoeff,inv_one,Polynomial.C_1,mul_one] at canonical
    convert canonical using 2
    apply Subsingleton.elim
  let e (i : T) := (normalizedFactors f).count i.val
  have he (i : T) : e i ≠ 0 := Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp i.property)
  have prod : F = ∏ i : T, (minpoly ℤ (α i))^(e i) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_pow,minp]
    change f = ∏ i : T, i.val ^ (normalizedFactors f).count i.val
    rw [Finset.prod_coe_sort T (fun g => g ^ (normalizedFactors f).count g), ← Finset.prod_multiset_count]
    simpa [fm.leadingCoeff] using (leadingCoeff_mul_prod_normalizedFactors f).symm
  have cost := @weight T _ L _ _ α e he (fac.trans (congrArg _ prod))
  have nz (i : T) (_ : i ∈ Finset.univ) : ((discr (L i)).natAbs : ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (L i))
  rw [Nat.cast_prod,Real.log_prod nz] at cost
  have ds : ∑ i : T, finrank ℚ (L i) ≤ n := by
    change ∑ i : T, finrank ℚ (AdjoinRoot i.val) ≤ n
    simp_rw [show ∀ i : T, finrank ℚ (AdjoinRoot i.val) = i.val.natDegree from
      fun _ => finrank_quotient_span_eq_natDegree]
    rw [Finset.sum_coe_sort T natDegree, ← deg, ← monic.natDegree_map (algebraMap ℤ ℚ),
      ← sum_natDegree_normalizedFactors,Finset.sum_multiset_map_count]
    exact Finset.sum_le_sum fun g hg => by
      change g.natDegree ≤ (normalizedFactors f).count g * g.natDegree
      exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hg))
  by_contra! none
  have upper (i : T) : Real.log ((discr (L i)).natAbs:ℝ) ≤ b*n*(finrank ℚ (L i):ℝ) := by
    have eqn := congrArg (aeval (a i) : ℤ[X] →ₐ[ℤ] L i) fac
    have pteq : (a i)^(n+1)+(1-a i)^(n+1)=1 := by
      simp only [sectionPoly,map_sub,map_add,map_pow,aeval_X,map_one,map_mul,root,mul_zero,
        sub_eq_zero] at eqn
      exact eqn
    exact (div_le_iff₀ (by exact_mod_cast (finrank_pos : 0 < finrank ℚ (L i)))).mp
      (none i.val (ir i) (props i).2.1 pteq)
  have u := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => upper i)
  rw [← Finset.mul_sum] at u
  have ds' : (∑ i : T, (finrank ℚ (L i):ℝ)) ≤ n := by exact_mod_cast ds
  have hU := u.trans (mul_le_mul_of_nonneg_left ds' (mul_nonneg hb (Nat.cast_nonneg n)))
  have circle := mul_le_mul_of_nonneg_left (circleSum_lower hn)
    (mul_nonneg (show 0 ≤ c by linarith) (Nat.cast_nonneg n))
  have npos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  nlinarith only [cost.trans hU,circle,mul_pos (sub_pos.mpr gap) (mul_pos npos npos)]

#print axioms exponential_root_discriminant
end FermatLargePointField
