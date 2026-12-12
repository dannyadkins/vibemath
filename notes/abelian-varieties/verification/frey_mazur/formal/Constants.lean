import frey_mazur.formal.Forms

set_option autoImplicit false
noncomputable section
namespace Coleman.Constants
open Forms MvPolynomial
variable {k l F : Type} [Field k] [Field l] [Field F] [Algebra k F] [Algebra l F]
    {n m N : ℕ} (e : k ≃+* l) (w : ∀ c, algebraMap l F (e c) = algebraMap k F c)

include w in
theorem independent {ι : Type} (x : ι → F) :
    AlgebraicIndependent k x ↔ AlgebraicIndependent l x :=
  (algebraicIndependent_ringHom_iff_of_comp_eq (x := x) e (RingHom.id F)
    Function.injective_id (RingHom.ext w)).symm

include w in
theorem basis {x : Fin n → F} (h : IsTranscendenceBasis k x) : IsTranscendenceBasis l x := by
  refine ⟨(independent e w x).mp h.1,?_⟩
  intro s hs le
  exact h.2 s ((independent e w (fun a : s => (a : F))).mpr hs) le

def other (D : Derivation k F F) : Derivation l F F where
  toFun := D
  map_add' := map_add D
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := e.surjective c
    have h := D.map_smul a x
    simp only [Algebra.smul_def] at h
    simpa only [RingHom.id_apply,Algebra.smul_def,w] using h
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

include w in
theorem pluri {D : Fin n → Derivation k F F} {c : F} (h : Pluri D m c) :
    Pluri (fun i => other e w (D i)) m c := by
  intro O ho hl
  obtain ⟨t,a,u,eq⟩ := h O ho (fun a => by rw [← w]; exact hl _)
  exact ⟨t,a,u,eq⟩

include w in
theorem big (h : Big k F) : Big l F := by
  rcases h with h|⟨n,x,D,m,c,b,inv,hm,hc,h,g⟩
  · left
    intro a
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id F)
      Function.injective_id (RingHom.ext w) (a := a)).mpr (h a)
  exact Or.inr ⟨n,x,fun i => other e w (D i),m,c,basis e w b,inv,hm,hc,pluri e w h,
    fun i => pluri e w (g i)⟩

#print axioms basis
#print axioms big

abbrev Poly (k : Type) [Field k] (N : ℕ) := MvPolynomial (Fin N) k

def transfer (T : Set (Poly k N)) : Set (Poly l N) := MvPolynomial.map e.toRingHom '' T

theorem hyperbolic {T : Set (Poly k N)} (h : Hyperbolic T) : Hyperbolic (transfer e T) := by
  intro R F _ _ _ _ _ _ _ _ q sur zero
  let _ : Algebra k R := ((algebraMap l R).comp e.toRingHom).toAlgebra
  let _ : Algebra k F := ((algebraMap l F).comp e.toRingHom).toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply l R F (e x)
  let a : Poly k N →ₐ[k] R :=
    { toRingHom := q.toRingHom.comp (MvPolynomial.map e.toRingHom)
      commutes' c := by
        change q (MvPolynomial.map e.toRingHom (C c)) = algebraMap l R (e c)
        rw [map_C]
        exact q.commutes _ }
  have onto : Function.Surjective a :=
    sur.comp (MvPolynomial.map_surjective e.toRingHom e.surjective)
  have g := h R F a onto (fun f hf => zero _ ⟨f,hf,rfl⟩)
  exact big e (fun _ => rfl) g

theorem degree {T : Set (Poly k N)} {s : ℕ} (h : ∀ f ∈ T, totalDegree f ≤ s) :
    ∀ f ∈ transfer e T, totalDegree f ≤ s := by
  rintro _ ⟨f,hf,rfl⟩
  rw [totalDegree,support_map_of_injective f e.injective]
  exact h f hf

def closure (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure ℚ ≃+* AlgebraicClosure K :=
  (IsAlgClosure.equivOfAlgebraic ℚ K (AlgebraicClosure K) (AlgebraicClosure ℚ)).symm.toRingEquiv

#print axioms hyperbolic
#print axioms degree
#print axioms closure

theorem finitely_many {T : Set (Poly k N)} (h : Hyperbolic T) :
    ∃ S : Finset (Poly k N), (S : Set (Poly k N)) ⊆ T ∧ Hyperbolic (S : Set (Poly k N)) := by
  classical
  obtain ⟨S,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Poly k N) T).mp
    (IsNoetherian.noetherian _)
  have same : Ideal.span T = Ideal.span (S : Set (Poly k N)) := eq
  refine ⟨S,sub,?_⟩
  intro R F _ _ _ _ _ _ _ _ q sur zero
  have le : Ideal.span T ≤ RingHom.ker q := by
    rw [same,Ideal.span_le]
    exact fun f hf => zero f hf
  exact h R F q sur fun f hf => le (Ideal.subset_span hf)

theorem bounded {b : ℕ} {T : Fin b → Set (Poly k N)} (h : ∀ i, Hyperbolic (T i)) :
    ∃ (s : ℕ) (S : Fin b → Set (Poly k N)), (∀ i, S i ⊆ T i) ∧
      (∀ i, ∀ f ∈ S i, totalDegree f ≤ s) ∧ ∀ i, Hyperbolic (S i) := by
  classical
  choose S hs hh using fun i => finitely_many (h i)
  let d (i : Fin b) := (S i).sup totalDegree
  refine ⟨Finset.univ.sup d,fun i => (S i : Set (Poly k N)),hs,?_,hh⟩
  intro i f hf
  exact (Finset.le_sup (f := totalDegree) (show f ∈ S i from hf)).trans
    (Finset.le_sup (f := d) (Finset.mem_univ i))

#print axioms finitely_many
#print axioms bounded
end Coleman.Constants
end
