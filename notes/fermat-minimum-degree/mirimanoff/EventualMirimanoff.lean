import LineOrbitExclusion

namespace FermatMirimanoff

open NumberField Module Polynomial Filter UniqueFactorizationMonoid FermatLargePointField
open FermatCriticalSpecialization

/-- The cusps and the two primitive sixth roots on the distinguished line. -/
noncomputable def standard : ℚ[X] := X*(X-1)*(X^2-X+1)

/-- For every sufficiently large prime, two distinct nonstandard Galois
orbits cannot occur on the actual distinguished line. -/
theorem unique_nonstandard_factor (abc : AbcInequalityRelative.Statement) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime → ∀ g h : ℚ[X],
      g.Monic → Irreducible g → g ∣ sectionPoly n → ¬g ∣ standard →
      h.Monic → Irreducible h → h ∣ sectionPoly n → ¬h ∣ standard → g = h := by
  classical
  let C₀ := fun t : ℕ => 2 ^ (4096*(t+1))^864
  have quarter := FermatLineUnitDegree.fermat_line_quarter C₀ (2^60) abc.2.1 (1/5) (by norm_num)
  filter_upwards [FermatLineOrbitExclusion.eventual_large_factor_unique abc,
    (tendsto_add_atTop_nat 1).eventually quarter,eventually_gt_atTop 1] with n unique rank hn
  intro hp
  obtain ⟨F,hm,deg,fac⟩ := normalized_section n hn hp
  let T := FermatLargePointField.factors F
  let L (i : T) := AdjoinRoot i.val
  let : ∀ i : T, Field (L i) := fun i => inferInstanceAs (Field (AdjoinRoot i.val))
  let : ∀ i : T, NumberField (L i) := fun i => inferInstanceAs (NumberField (AdjoinRoot i.val))
  obtain ⟨α,e,b,coordinate,gen,root,he,prod,ds⟩ := factor_data F hm
  rw [deg] at ds
  have line (i : T) : (α i:L i)^(n+1)+(1-(α i:L i))^(n+1)=1 := by
    have atRoot : aeval (α i:L i) F = 0 := by rw [coordinate]; exact root i
    have eqn := congrArg (aeval (α i:L i) : ℤ[X] →ₐ[ℤ] L i) fac
    simpa only [sectionPoly,map_sub,map_add,map_pow,aeval_X,map_one,map_mul,atRoot,mul_zero,
      sub_eq_zero] using eqn
  have large (i : T) (hns : ¬i.val ∣ standard) : n ≤ 5*finrank ℚ (L i) := by
    let z := (b i).gen
    have zr : z = AdjoinRoot.root i.val := (gen i).trans (coordinate i)
    have surviving : z*(z-1)*(z^2-z+1) ≠ 0 := by
      rw [zr]
      have h := mt (AdjoinRoot.mk_eq_zero (f := i.val) (g := standard)).mp hns
      simpa [standard] using h
    have h₀ : z ≠ 0 := fun h => surviving (by rw [h]; ring)
    have h₁ : 1-z ≠ 0 := fun h => surviving (by rw [← sub_eq_zero.mp h]; ring)
    have hQ : z^2-z+1 ≠ 0 := fun h => surviving (by rw [h,mul_zero])
    have eqn : z^(n+1)+(1-z)^(n+1)=1 := by change (b i).gen^(n+1)+(1-(b i).gen)^(n+1)=1; rw [gen]; exact line i
    have h := rank hp (L i) (b i) h₀ h₁ hQ eqn
    rw [Nat.cast_succ] at h
    have : (n:ℝ) ≤ 5*(finrank ℚ (L i):ℝ) := by linarith only [h]
    exact_mod_cast this
  have id := @unique hp T _ L _ _ b α e gen he (fac.trans (congrArg _ prod)) line ds
  have eqQ : sectionPoly (R := ℚ) n = C ((n:ℚ)+1)*F.map (algebraMap ℤ ℚ) := by
    simpa [sectionPoly] using congrArg (Polynomial.map (algebraMap ℤ ℚ)) fac
  have mem {g : ℚ[X]} (mg : g.Monic) (ig : Irreducible g) (dg : g ∣ sectionPoly n) : g ∈ T := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_normalizedFactors_iff (hm.map (algebraMap ℤ ℚ)).ne_zero).mpr
    rw [eqQ] at dg
    exact ⟨ig,mg,(isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity : (n:ℚ)+1 ≠ 0))).dvd_mul_left.mp dg⟩
  intro g h mg ig dg ng mh ih dh nh
  exact congrArg Subtype.val (id ⟨g,mem mg ig dg⟩ ⟨h,mem mh ih dh⟩
    (large _ ng) (large _ nh))

#print axioms unique_nonstandard_factor
end FermatMirimanoff
