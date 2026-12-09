import CriticalPlace

namespace FermatFractionalPlace
open NumberField Polynomial IsDedekindDomain FermatCriticalPlace

private theorem lift_fraction {R : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal]
    (s b : R) (unit : s ∉ P) : ∃ a : R, b-s*a ∈ P^2 := by
  let _ := Ideal.Quotient.field P
  let π := Ideal.Quotient.mk P
  have ne : π s ≠ 0 := fun h => unit (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (I := P) (π s)⁻¹
  have e : 1-s*u ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change π (1-s*u)=0; rw [map_sub,map_one,map_mul,hu,mul_inv_cancel₀ ne,sub_self])
  refine ⟨u*(2-s*u)*b,?_⟩
  rw [show b-s*(u*(2-s*u)*b)=(1-s*u)^2*b by ring]
  exact (P^2).mul_mem_right _ (Ideal.pow_mem_pow e _)

private theorem quotient_eval {R : Type*} [CommRing R] (J : Ideal R) {a b : R}
    (eq : b-a ∈ J) (f : ℤ[X]) :
    Ideal.Quotient.mk J (aeval b f)=Ideal.Quotient.mk J (aeval a f) := by
  have e : Ideal.Quotient.mkₐ ℤ J b=Ideal.Quotient.mkₐ ℤ J a := Ideal.Quotient.eq.mpr eq
  exact (aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ J) b f).symm.trans
    ((congrArg (fun t => aeval t f) e).trans (aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ J) a f))

private theorem scale_congr {R : Type*} [CommRing R] (J : Ideal R) (a b : R) (s : ℤ)
    (eq : b-(s:R)*a ∈ J) (f : ℤ[X]) :
    Ideal.Quotient.mk J (aeval b (f.scaleRoots s)) =
      Ideal.Quotient.mk J ((s:R)^f.natDegree*aeval a f) := by
  apply (quotient_eval J eq (f.scaleRoots s)).trans
  exact congrArg (Ideal.Quotient.mk J) (scaleRoots_eval₂_mul (algebraMap ℤ R) a s)

/-- Integral b represents the critical coordinate b/s. At each selected
prime s is invertible. Discriminants on the right belong to the original
section F, including for nonmonic F and nonintegral critical coordinates. -/
theorem fractional_places_dvd {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (b : ∀ i, 𝓞 (K i)) (H F : ℤ[X]) (hd : 0<F.natDegree) (s : ℤ)
    (gen : ∀ i, Algebra.adjoin ℚ {(b i:K i)}=⊤) (root : ∀ i, aeval (b i) H=0)
    (distinct : Function.Injective (fun i => minpoly ℤ (b i)))
    (S : ∀ i, Finset (HeightOneSpectrum (𝓞 (K i))))
    (simple : ∀ i, ∀ P ∈ S i, aeval (b i) H.derivative ∉ P.asIdeal)
    (units : ∀ i, ∀ P ∈ S i, (s:𝓞 (K i)) ∉ P.asIdeal ∧ (F.leadingCoeff:𝓞 (K i)) ∉ P.asIdeal)
    (digit : ∀ i, ∀ P ∈ S i, aeval (b i) (F.scaleRoots s) ∈ P.asIdeal ∧
        aeval (b i) (F.scaleRoots s) ∉ P.asIdeal^2 ∧ aeval (b i) (F.derivative.scaleRoots s) ∈ P.asIdeal) :
    (∏ i, ∏ P ∈ S i, Ideal.absNorm P.asIdeal) ∣
      ∏ j : FermatNonmonicContact.orbits F, (discr (AdjoinRoot j.val)).natAbs := by
  classical
  let C := Σ i, S i
  let P (c : C) := c.2.val.asIdeal
  have good (c : C) : (s:𝓞 (K c.1)) ∉ P c := (units _ _ c.2.property).1
  choose a ha using (fun c : C => lift_fraction (P c) (s:𝓞 (K c.1)) (b c.1) (good c))
  have eq (c : C) : b c.1-(s:𝓞 (K c.1))*a c ∈ P c := Ideal.pow_le_self (by decide : 2≠0) (ha c)
  let ρ (c : C) := centerMap (a c) (P c)
  have compose (c : C) (f : ℤ[X]) : centerMap (b c.1) (P c) f = ρ c (f.comp (Polynomial.C s*X)) := by
    change Ideal.Quotient.mk _ (aeval _ f)=Ideal.Quotient.mk _ (aeval _ _)
    rw [aeval_comp,map_mul,aeval_C,aeval_X]
    exact quotient_eval _ (eq c) f
  have onto (c : C) : Function.Surjective (ρ c) := by
    intro z
    obtain ⟨f,hf⟩ := center_onto _ (gen c.1) H (root c.1) _ (simple _ _ c.2.property) z
    exact ⟨_,(compose c f).symm.trans hf⟩
  have inj : Function.Injective (fun c : C => RingHom.ker (ρ c)) := by
    intro c v he
    apply centers_injective b H gen root distinct S simple
    ext f
    have mem (u : C) : f ∈ RingHom.ker (centerMap (b u.1) (P u)) ↔
        f.comp (Polynomial.C s*X) ∈ RingHom.ker (ρ u) := by
      change _=0 ↔ _=0; rw [compose]
    change RingHom.ker (ρ c)=RingHom.ker (ρ v) at he
    exact (mem c).trans (he ▸ (mem v).symm)
  have h := lifted_places_dvd (fun c : C => K c.1) a (fun c => c.2.val) onto inj F hd
    (fun c => (units _ _ c.2.property).2) (fun c => by
      have descend (g : ℤ[X]) (hz : aeval (b c.1) (g.scaleRoots s) ∈ P c) : aeval (a c) g ∈ P c := by
        have e := (scale_congr _ _ _ _ (eq c) g).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
        exact (c.2.val.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.mp e)).resolve_left
          (fun h => good c (c.2.val.isPrime.mem_of_pow_mem _ h))
      obtain ⟨z,d,w⟩ := digit _ _ c.2.property
      refine ⟨descend _ z,?_,descend _ w⟩
      intro bad
      apply d
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply (scale_congr _ _ _ _ (ha c) F).trans
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (((P c)^2).mul_mem_left _ bad))
  have prod (i : ι) : (∏ v : S i, Ideal.absNorm v.val.asIdeal)=∏ v ∈ S i, Ideal.absNorm v.asIdeal :=
    Finset.prod_coe_sort (S i) fun v : HeightOneSpectrum (𝓞 (K i)) => Ideal.absNorm v.asIdeal
  simpa only [C,Fintype.prod_sigma,prod] using h

#print axioms fractional_places_dvd
end FermatFractionalPlace
