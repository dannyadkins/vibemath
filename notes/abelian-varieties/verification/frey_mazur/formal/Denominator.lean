import frey_mazur.formal.Reading

set_option autoImplicit false
noncomputable section
namespace Coleman.Denominator
open AlgebraicGeometry CategoryTheory Set Reading
variable {R S : CommRingCat.{0}} {X : Scheme.{0}} {ι : Type} [Finite ι]

theorem reduce (h : R) (f : ι → Localization.Away h) :
    ∃ (n : ℕ) (a : ι → R), ∀ j,
      algebraMap R (Localization.Away h) (a j) =
        algebraMap R (Localization.Away h) (h^(n+1)) * f j := by
  obtain ⟨⟨b,n,hb⟩,s⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers h) f
  have e (i : ι) : ∃ a : R, algebraMap R (Localization.Away h) a =
      algebraMap R (Localization.Away h) b * f i := by
    rw [← Algebra.smul_def]
    exact s i
  choose a ha using e
  refine ⟨n,fun j => h * a j,?_⟩
  intro j
  rw [map_mul,ha,pow_succ',← hb,map_mul,mul_assoc]

def away (h : R) : Spec (.of (Localization.Away h)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away h)))

instance openAway (h : R) : IsOpenImmersion (away h) := by unfold away;infer_instance

theorem range_away (h : R) :
    range (away h) = (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away h) h

theorem transition (v : Spec R ⟶ X) [IsOpenImmersion v]
    (u : Spec S ⟶ X) [IsOpenImmersion u] (h : R)
    (sub : v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) ⊆ range u)
    (w : ι → S) :
    ∃ (n : ℕ) (a : ι → R), ∀ z : Strong.Points ℂ X,
      loc z ∈ v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) →
      ∀ j, Reading.read v (a j) z = Reading.read v (h^(n+1)) z * Reading.read u (w j) z := by
  have eq : range (away h ≫ v) = v '' (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum R)) := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,range_away]
  let l := IsOpenImmersion.lift u (away h ≫ v) (eq.symm ▸ sub)
  obtain ⟨φ,e⟩ := Spec.map_surjective l
  have fac : Spec.map φ ≫ u = away h ≫ v := by rw [e];exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨n,a,m⟩ := reduce h (fun j => φ.hom (w j))
  refine ⟨n,a,?_⟩
  intro z hz j
  rw [← eq] at hz
  obtain ⟨t,rfl⟩ := (enter (away h ≫ v) z).mp hz
  rw [← Category.assoc,get,get,Category.assoc,← fac,← Category.assoc,get]
  obtain ⟨p,rfl⟩ := Spec.map_surjective t
  simp only [Strong.value,away,← Spec.map_comp,Spec.preimage_map]
  change p.hom (algebraMap R (Localization.Away h) (a j)) =
    p.hom (algebraMap R (Localization.Away h) (h^(n+1))) * p.hom (φ.hom (w j))
  rw [m,map_mul]

#print axioms reduce
#print axioms transition
end Coleman.Denominator
end
