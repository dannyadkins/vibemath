import GeometricContact
import CriticalSpecialization

namespace FermatLineFieldDiscriminant

open NumberField Module Polynomial FermatCriticalPrimeWeight FermatCriticalSpecialization

private theorem section_scalar {R : Type} [CommRing R] (n : ℕ) (F : ℤ[X])
    (fac : sectionPoly n = C ((n:ℤ)+1)*F) (a : R) :
    (sectionPoly n).eval a = ((n:R)+1)*aeval a F ∧
    (sectionPoly n).derivative.eval a = ((n:R)+1)*aeval a F.derivative := by
  let φ := Int.castRingHom R
  have eqn := congrArg (Polynomial.map φ) fac
  rw [show (sectionPoly (R := ℤ) n).map φ = sectionPoly n by simp [sectionPoly], Polynomial.map_mul,
    Polynomial.map_C, map_add, map_natCast, map_one] at eqn
  rw [eqn,derivative_mul,derivative_C,zero_mul,zero_add,derivative_map]
  simp only [eval_mul,eval_C,eval_map,aeval_def]
  exact ⟨rfl,rfl⟩

/-- Total good critical weight is at most the log discriminant of the
product of the actual point fields. This is an unconditional arithmetic
inequality. The list may contain one field per distinct irreducible factor,
with repetitions recorded only in the multiplicities. -/
theorem weight_le_field_discriminants {I K : Type} [Fintype I] [Field K] [NumberField K]
    (n : ℕ) (hn : 0 < n)
    (L : I → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (α : ∀ i, 𝓞 (L i)) (e : I → ℕ) (he : ∀ i, e i ≠ 0)
    (fac : sectionPoly n = C ((n:ℤ)+1)*(∏ i, (minpoly ℤ (α i))^(e i))) :
    totalWeightAt K n (6*n*(n+1)) (by positivity) ≤ Real.log (∏ i, (discr (L i)).natAbs : ℕ) := by
  classical
  let F := ∏ i, (minpoly ℤ (α i))^(e i)
  let D := ∏ i, (discr (L i)).natAbs
  have nonzero : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Int.natAbs_ne_zero.mpr (discr_ne_zero (L i))
  apply totalWeightAt_le_log_of_local_count _ _ _ _ nonzero
  intro v
  let P := v.asIdeal
  let κ := (𝓞 K) ⧸ P
  let : Field κ := Ideal.Quotient.field P
  let : Finite κ := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let q := ringChar κ
  let : Fact q.Prime := ⟨CharP.char_is_prime κ q⟩
  let ψ := Ideal.Quotient.mk P
  let T := retainedRoots n hn v
  let S := T.image (center n)
  obtain ⟨distinct,localData⟩ := retained_center_data n hn v
  have nodes : Set.InjOn ψ (S : Set (𝓞 K)) := by
    intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg (center n) (distinct hi hj hab)
  have card : S.card = T.card := Finset.card_image_of_injOn fun i hi j hj h =>
    distinct hi hj (congrArg ψ h)
  have hk : RingHom.ker ψ = P := Ideal.mk_ker
  have divides := FermatGeometricContact.geometric_nodes q ψ S nodes L α e he F rfl
  have qr : q^T.card ∣ D := by
    rw [← card]
    apply divides
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨van,first,der,scalar⟩ := localData i hi
    obtain ⟨v₁,d₁⟩ := section_scalar n F fac (center n i)
    rw [v₁] at van first
    rw [d₁] at der
    rw [hk]
    refine ⟨Ideal.Quotient.eq_zero_iff_mem.mpr ((v.isPrime.mem_or_mem van).resolve_left scalar),
      ?_, Ideal.Quotient.eq_zero_iff_mem.mpr ((v.isPrime.mem_or_mem der).resolve_left scalar)⟩
    exact fun h => first ((P^2).mul_mem_left _ h)
  apply (mem_pow_iff_le_order (K := K) (x := (D:𝓞 K)) (by exact_mod_cast nonzero) v T.card).mp
  have qm : (q:𝓞 K) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change ψ (q:𝓞 K) = 0
    rw [map_natCast]; exact CharP.cast_eq_zero κ q)
  obtain ⟨c,hc⟩ := qr
  rw [hc,Nat.cast_mul,Nat.cast_pow]
  exact (P^T.card).mul_mem_right _ (Ideal.pow_mem_pow qm _)

open Filter

/-- Near-full critical height survives passage to the maximal orders.
No polynomial discriminant or index is an input to the statement. -/
theorem eventual_point_field_discriminants (abc : AbcInequalityRelative.Statement)
    (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (L : I → Type)
      [∀ i, Field (L i)] [∀ i, NumberField (L i)] (α : ∀ i, 𝓞 (L i)) (e : I → ℕ),
      (∀ i, e i ≠ 0) → sectionPoly n = C ((n:ℤ)+1)*(∏ i, (minpoly ℤ (α i))^(e i)) →
      c*(n*circleSum n) ≤ Real.log (∏ i, (discr (L i)).natAbs : ℕ) := by
  filter_upwards [critical_coverage_of_relative_abc abc c hc, eventually_gt_atTop 1] with n h hn
  intro I _ L _ _ α e he fac
  let : NeZero n := ⟨by omega⟩
  have cyclo (A : Algebra ℚ (CyclotomicField n ℚ)) :
      @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ A := by
    rw [Subsingleton.elim A (CyclotomicField.algebra n ℚ)]
    exact CyclotomicField.isCyclotomicExtension n ℚ
  exact (@h hn (CyclotomicField n ℚ) _ _ (cyclo _)).trans
    (weight_le_field_discriminants (K := CyclotomicField n ℚ) n (by omega) L α e he fac)

#print axioms weight_le_field_discriminants
#print axioms eventual_point_field_discriminants
end FermatLineFieldDiscriminant
