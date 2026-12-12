import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace FermatPlaneTrace

open MvPolynomial NumberField
open scoped Classical
abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

noncomputable def jac {R : Type*} [CommRing R] (F G : Plane R) (w : Fin 2 → R) : R :=
  eval w (pderiv 0 F) * eval w (pderiv 1 G) - eval w (pderiv 1 F) * eval w (pderiv 0 G)

private theorem columns {R : Type*} [CommRing R] (F : Plane R) (w : Fin 2 → R) :
    ∃ a b : Plane R, F - C (eval w F) = (X 0 - C (w 0))*a + (X 1-C (w 1))*b ∧
      eval w a = eval w (pderiv 0 F) ∧ eval w b = eval w (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0,0, by simp, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,h,ha,hb⟩ := hf
    obtain ⟨c,d,k,hc,hd⟩ := hg
    exact ⟨a+c,b+d,by simp only [map_add]; linear_combination h+k,by simp [ha,hc],by simp [hb,hd]⟩
  | mul_X f i hf =>
    obtain ⟨a,b,h,ha,hb⟩ := hf
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl | rfl
    · refine ⟨a*X 0+C (eval w f), b*X 0, ?_, ?_, ?_⟩
      · simp only [map_mul, eval_X]
        linear_combination X 0*h
      · simp [ha, mul_comm, add_comm]
      · simp [hb, mul_comm]
    · refine ⟨a*X 1,b*X 1+C (eval w f), ?_, ?_, ?_⟩
      · simp only [map_mul, eval_X]
        linear_combination X 1*h
      · simp [ha, mul_comm]
      · simp [hb, mul_comm, add_comm]

/-- One integral polynomial separates a chosen plane zero from every other zero
after any change of coefficient ring to a domain. Its value is the Jacobian. -/
theorem separator {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (F G : Plane R) (w : Fin 2 → R) (hf : eval w F = 0) (hg : eval w G = 0) :
    ∃ D : Plane R, eval w D = jac F G w ∧ ∀ (φ : R →+* S) (v : Fin 2 → S),
      eval₂Hom φ v F = 0 → eval₂Hom φ v G = 0 → v ≠ φ ∘ w → eval₂Hom φ v D = 0 := by
  obtain ⟨a,b,h,ha,hb⟩ := columns F w
  obtain ⟨c,d,k,hc,hd⟩ := columns G w
  refine ⟨a*d-b*c,by simp [jac,ha,hb,hc,hd],?_⟩
  intro φ v vf vg ne
  let ev := eval₂Hom φ v
  have l := congrArg ev h
  have m := congrArg ev k
  simp only [ev,map_add,map_sub,map_mul,eval₂Hom_X',eval₂Hom_C,hf,hg,vf,vg,map_zero,sub_zero] at l m
  by_contra nz
  have at_zero : v 0-φ (w 0) = 0 := by
    apply (mul_eq_zero.mp (show (v 0-φ (w 0))*ev (a*d-b*c) = 0 by
      rw [map_sub,map_mul,map_mul]; linear_combination -ev d*l+ev b*m)).resolve_right nz
  have at_one : v 1-φ (w 1) = 0 := by
    apply (mul_eq_zero.mp (show (v 1-φ (w 1))*ev (a*d-b*c) = 0 by
      rw [map_sub,map_mul,map_mul]; linear_combination ev c*l-ev a*m)).resolve_right nz
  exact ne (by funext i; fin_cases i; exact sub_eq_zero.mp at_zero; exact sub_eq_zero.mp at_one)

section Trace
variable {R S k L Ω : Type*} [CommRing R] [CommRing S] [Field k] [Field L] [Field Ω]
  [Algebra k L] [Algebra k Ω] [FiniteDimensional k L] [Algebra.IsSeparable k L] [IsAlgClosed Ω]

/-- Taking the traces of the coefficients produces a base-ring polynomial
whenever the multiplier belongs to the trace dual of the coefficient order. -/
private theorem trace_polynomial (a : R →+* k) (b : S →+* L) (z : L)
    (ht : ∀ s, ∃ r, a r = Algebra.trace k L (z * b s)) (D : Plane S) :
    ∃ H : Plane R, ∀ v : Fin 2 → Ω, eval₂Hom ((algebraMap k Ω).comp a) v H =
      ∑ σ : L →ₐ[k] Ω, σ z * eval₂Hom (σ.toRingHom.comp b) v D := by
  classical
  choose c hc using ht
  refine ⟨∑ m ∈ D.support, monomial m (c (D.coeff m)), ?_⟩
  intro v
  simp only [map_sum, eval₂Hom_monomial, RingHom.comp_apply, hc, trace_eq_sum_embeddings Ω,
    map_mul, Finset.sum_mul, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro m _
  exact mul_assoc _ _ _

/-- The polynomial with traced coefficients isolates the geometric orbit of an
integral simultaneous zero. The conclusion takes place over a splitting field. -/
theorem trace_separator (a : R →+* k) (b : S →+* L) (ι : R →+* S)
    (compat : b.comp ι = (algebraMap k L).comp a)
    (F G : Plane R) (w : Fin 2 → S) (hf : eval w (map ι F) = 0)
    (hg : eval w (map ι G) = 0) (z : L)
    (ht : ∀ s, ∃ r, a r = Algebra.trace k L (z * b s)) :
    ∃ H : Plane R, ∀ v : Fin 2 → Ω,
      eval₂Hom ((algebraMap k Ω).comp a) v F = 0 →
      eval₂Hom ((algebraMap k Ω).comp a) v G = 0 →
      eval₂Hom ((algebraMap k Ω).comp a) v H =
        ∑ σ : L →ₐ[k] Ω, if v = σ.toRingHom.comp b ∘ w then
          σ (z * b (jac (map ι F) (map ι G) w)) else 0 := by
  classical
  obtain ⟨D,diagonal,off⟩ := separator (S := Ω) (map ι F) (map ι G) w hf hg
  obtain ⟨H,Hval⟩ := trace_polynomial (Ω := Ω) a b z ht D
  refine ⟨H,?_⟩
  intro v vf vg
  rw [Hval]
  apply Finset.sum_congr rfl
  intro σ _
  let φ := σ.toRingHom.comp b
  have maps : φ.comp ι = (algebraMap k Ω).comp a := by
    ext r
    have h := DFunLike.congr_fun compat r
    change σ ((b.comp ι) r) = _
    rw [h]
    exact σ.commutes (a r)
  split_ifs with e
  · rw [e,coe_eval₂Hom,← eval₂_comp,diagonal,map_mul]
    rfl
  · have fzero : eval₂Hom φ v (map ι F)=0 := by rw [eval₂Hom_map_hom,maps,vf]
    have gzero : eval₂Hom φ v (map ι G)=0 := by rw [eval₂Hom_map_hom,maps,vg]
    rw [off φ v fzero gzero e,mul_zero]


/-- When the pair generates the point field, the traced polynomial has the
prescribed Jacobian times trace-dual value in that field itself. -/
theorem interpolate_one (a : R →+* k) (b : S →+* L) (ι : R →+* S)
    (compat : b.comp ι = (algebraMap k L).comp a)
    (F G : Plane R) (w : Fin 2 → S) (hf : eval w (map ι F)=0)
    (hg : eval w (map ι G)=0)
    (gen : Algebra.adjoin k (Set.range (b ∘ w)) = ⊤)
    (z : L) (ht : ∀ s, ∃ r, a r = Algebra.trace k L (z*b s)) :
    ∃ H : Plane R, b (eval₂Hom ι w H) = z * b (jac (map ι F) (map ι G) w) := by
  classical
  let Ω := AlgebraicClosure k
  let σ : L →ₐ[k] Ω := IsAlgClosed.lift
  let v := σ.toRingHom.comp b ∘ w
  let ψ := (algebraMap k Ω).comp a
  have mapEv (P : Plane R) : σ (b (eval₂Hom ι w P)) = eval₂Hom ψ v P := by
    change σ.toRingHom.comp b (eval₂Hom ι w P) = _
    rw [map_eval₂Hom]
    apply eval₂Hom_congr _ rfl rfl
    ext r
    have e := DFunLike.congr_fun compat r
    change σ ((b.comp ι) r) = _
    rw [e]
    exact σ.commutes (a r)
  have fv (P : Plane R) (h : eval w (map ι P) = 0) : eval₂Hom ψ v P = 0 := by
    rw [← mapEv]
    rw [eval_map] at h
    simp [coe_eval₂Hom,h]
  obtain ⟨H,h⟩ := trace_separator (Ω := Ω) a b ι compat F G w hf hg z ht
  refine ⟨H,σ.injective ?_⟩
  change σ (b (eval₂Hom ι w H)) = σ _
  rw [mapEv H, h v (fv F hf) (fv G hg)]
  rw [Finset.sum_eq_single σ]
  · simp [v]
  · intro τ _ ne
    apply ite_eq_right
    intro e
    apply ne
    apply AlgHom.ext_of_adjoin_eq_top gen
    rintro _ ⟨i,rfl⟩
    exact (congrFun e i).symm
  · simp

/-- Divisibility in the maximal order of the actual number field, with both
integral coordinates as generators and arbitrary index of their order. -/
theorem jac_mem_different {K : Type*} [Field K] [NumberField K]
    (F G : Plane ℤ) (w : Fin 2 → 𝓞 K)
    (hf : eval w (map (algebraMap ℤ (𝓞 K)) F) = 0)
    (hg : eval w (map (algebraMap ℤ (𝓞 K)) G) = 0)
    (gen : Algebra.adjoin ℚ (Set.range (algebraMap (𝓞 K) K ∘ w)) = ⊤) :
    jac (map (algebraMap ℤ (𝓞 K)) F) (map (algebraMap ℤ (𝓞 K)) G) w ∈
      differentIdeal ℤ (𝓞 K) := by
  let J := jac (map (algebraMap ℤ (𝓞 K)) F) (map (algebraMap ℤ (𝓞 K)) G) w
  have mem : algebraMap (𝓞 K) K J ∈ IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) := by
    rw [coeSubmodule_differentIdeal ℤ ℚ]
    apply Submodule.mem_div_iff_forall_mul_mem.mpr
    intro z hz
    have ht (s : 𝓞 K) : ∃ r : ℤ, algebraMap ℤ ℚ r = Algebra.trace ℚ K (z*algebraMap (𝓞 K) K s) := by
      apply (Submodule.mem_traceDual.mp hz (algebraMap (𝓞 K) K s) ?_)
      exact Submodule.mem_one.mpr ⟨s,rfl⟩
    obtain ⟨H,h⟩ := interpolate_one (algebraMap ℤ ℚ) (algebraMap (𝓞 K) K)
      (algebraMap ℤ (𝓞 K)) (by ext r; simp) F G w hf hg gen z ht
    exact Submodule.mem_one.mpr ⟨eval₂Hom (algebraMap ℤ (𝓞 K)) w H,by simpa [J,mul_comm] using h⟩
  obtain ⟨x,hx,eq⟩ := (IsLocalization.mem_coeSubmodule _ _).mp mem
  change J ∈ differentIdeal ℤ (𝓞 K)
  rwa [← IsFractionRing.injective (𝓞 K) K eq]

#print axioms interpolate_one
#print axioms jac_mem_different

#print axioms trace_separator
end Trace
end FermatPlaneTrace
