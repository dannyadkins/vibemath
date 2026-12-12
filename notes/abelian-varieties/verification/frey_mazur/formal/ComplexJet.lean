import frey_mazur.formal.Points

set_option autoImplicit false
noncomputable section
namespace Coleman.ComplexJet
open AlgebraicGeometry CategoryTheory Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
  {R : CommRingCat.{0}} {X Y : Scheme.{0}}

def ring (x : E) : Subring (E → ℂ) where
  carrier := { f : E → ℂ | ContDiffAt ℂ 2 f x }
  one_mem' := show ContDiffAt ℂ 2 (fun _ : E => (1 : ℂ)) x from contDiffAt_const
  zero_mem' := show ContDiffAt ℂ 2 (fun _ : E => (0 : ℂ)) x from contDiffAt_const
  add_mem' := by
    intro f g h k
    change ContDiffAt ℂ 2 f x at h
    change ContDiffAt ℂ 2 g x at k
    exact h.add k
  mul_mem' := by
    intro f g h k
    change ContDiffAt ℂ 2 f x at h
    change ContDiffAt ℂ 2 g x at k
    exact h.mul k
  neg_mem' := by
    intro f h
    change ContDiffAt ℂ 2 f x at h
    exact h.neg

def val (x t : E) : ring x →+* ℂ where
  toFun f := f.val t
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev point (x t : E) : Spec (.of ℂ) ⟶ Spec (.of (ring x)) :=
  Spec.map (CommRingCat.ofHom (val x t))

def family (a : Spec (.of (ring x)) ⟶ X) (t : E) : Strong.Points ℂ X :=
  point x t ≫ a

def pre (j : E → E) (h : j =ᶠ[𝓝 x] id) : ring x →+* ring x where
  toFun f := ⟨f.val ∘ j,ContDiffAt.congr_of_eventuallyEq (show ContDiffAt ℂ 2 f.val x from f.property) (h.fun_comp f.val)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem unit {g : ring x} (h : ∀ t, g.val t ≠ 0) : IsUnit g := by
  let k : ContDiffAt ℂ 2 g.val x := g.property
  refine isUnit_iff_exists_inv.mpr ⟨⟨fun t => (g.val t)⁻¹,k.inv (h x)⟩,?_⟩
  apply Subtype.ext
  funext t
  exact mul_inv_cancel₀ (h t)

/-- Shrink into a basic open by changing the parameter only away from x. -/
theorem shrink (W : Set (PrimeSpectrum (ring x))) (op : IsOpen W)
    (h : point x x (IsLocalRing.closedPoint ℂ) ∈ W) :
    ∃ b : Spec (.of (ring x)) ⟶ Spec (.of (ring x)), Set.range b ⊆ W ∧
    ∀ᶠ t in 𝓝 x, point x t ≫ b = point x t := by
  classical
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,hm,hs⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h op
  have nz : a.val x ≠ 0 := by
    intro eq
    apply (PrimeSpectrum.mem_basicOpen a _).mp hm
    change a.val x ∈ (IsLocalRing.closedPoint ℂ).asIdeal
    rw [eq]
    exact Ideal.zero_mem _
  let j := fun t => if a.val t = 0 then x else t
  have k : ContDiffAt ℂ 2 a.val x := a.property
  have hj : j =ᶠ[𝓝 x] id := by
    filter_upwards [k.continuousAt.eventually_ne nz] with t ht
    exact ite_eq_right ht
  refine ⟨Spec.map (CommRingCat.ofHom (pre j hj)),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    apply hs
    apply (PrimeSpectrum.mem_basicOpen a _).mpr
    have : p.asIdeal.IsPrime := p.isPrime
    apply Ideal.notMem_of_isUnit p.asIdeal (unit (g := pre j hj a) ?_)
    intro t
    change a.val (if a.val t = 0 then x else t) ≠ 0
    split
    · exact nz
    · assumption
  filter_upwards [hj] with t ht
  rw [point,← Spec.map_comp]
  exact congrArg (point x) ht

#print axioms shrink

theorem regular (a : Spec (.of (ring x)) ⟶ Spec R) (r : R) :
    ContDiffAt ℂ 2 (fun t => Strong.value ℂ r (family a t)) x := by
  obtain ⟨u,rfl⟩ := Spec.map_surjective a
  simp only [Strong.value,family,point,← Spec.map_comp,Spec.preimage_map]
  exact (u.hom r).property

theorem coordinates (v : Spec R ⟶ X) [IsOpenImmersion v]
    (a : Spec (.of (ring x)) ⟶ X) (p : Strong.Points ℂ (Spec R))
    (hp : p ≫ v = family a x) :
    ∃ b : Spec (.of (ring x)) ⟶ Spec R, ∀ᶠ t in 𝓝 x, family b t ≫ v = family a t := by
  have h : point x x (IsLocalRing.closedPoint ℂ) ∈ a ⁻¹' Set.range v :=
    ⟨p (IsLocalRing.closedPoint ℂ),congrArg (fun q : Strong.Points ℂ X =>
      q (IsLocalRing.closedPoint ℂ)) hp⟩
  obtain ⟨j,hj,e⟩ := shrink _ ((IsOpenImmersion.isOpen_range v).preimage a.continuous) h
  have f : Set.range (j ≫ a) ⊆ Set.range v := by
    rintro _ ⟨t,rfl⟩
    exact hj ⟨t,rfl⟩
  refine ⟨IsOpenImmersion.lift v _ f,?_⟩
  filter_upwards [e] with t ht
  rw [family,Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc,ht]
  rfl

def algebra {K : Type} [Field K] [Algebra K R] [Algebra K ℂ]
    (a : E → (R →ₐ[K] ℂ)) (h : ∀ r, ContDiffAt ℂ 2 (fun t => a t r) x) :
    R →+* ring x where
  toFun r := ⟨fun t => a t r,h r⟩
  map_one' := Subtype.ext (funext fun t => map_one (a t))
  map_zero' := Subtype.ext (funext fun t => map_zero (a t))
  map_mul' p q := Subtype.ext (funext fun t => map_mul (a t) p q)
  map_add' p q := Subtype.ext (funext fun t => map_add (a t) p q)

theorem assemble {K : Type} [Field K] [Algebra K R] [Algebra K ℂ]
    (a : E → (R →ₐ[K] ℂ)) (h : ∀ r, ContDiffAt ℂ 2 (fun t => a t r) x) :
    ∃ b : Spec (.of (ring x)) ⟶ Spec R, ∀ t,
      family b t = Spec.map (CommRingCat.ofHom (a t).toRingHom) := by
  refine ⟨Spec.map (CommRingCat.ofHom (algebra a h)),?_⟩
  intro t
  rw [family,point,← Spec.map_comp]
  rfl

#print axioms regular
#print axioms coordinates
#print axioms assemble
end Coleman.ComplexJet
end
