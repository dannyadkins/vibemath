import frey_mazur.TraceTest
import frey_mazur.Hyperbolic
import frey_mazur.IntermediateRigidity

/-! Independent collision proof. Only use the trace tests and the identity.
There is no assumption about primitive idempotents or lifting a centralizer. -/
namespace Coleman.TraceTest
open Module
variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype J] [DecidableEq J]
variable (τ : Module.End F V →ₗ[F] F) (b : J → Module.End F V)
variable (φ : I → V →ₗ[F] F)

noncomputable def checkVec (i : I) (v : V) (z : Quad V) : Quad V :=
  let c := fun x => probe τ b (φ i) x v
  ((c z.1.1, c z.1.2),(c z.2.1, c z.2.2))

@[simp] theorem probe_zero (f : V →ₗ[F] F) : probe τ b f 0 = 0 := by
  have hz : (fun j => f (b j 0)) = (0 : J → F) := by funext i; simp
  unfold probe
  rw [hz, map_zero]
  simp
theorem change_label
    (sep : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (unit : (1 : Module.End F V) ∈ Submodule.span F (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (f : Module.End F V) (orth : ∀ i, τ (f * b i) = 0)
    (s t : F) (hs : s ≠ 0) (x y : V)
    (h : y = s • f x)
    (ht : ∀ i v, probe τ b (φ i) y v = s • f (probe τ b (φ i) x v)) :
    y = t • f x ∧ ∀ i v, probe τ b (φ i) y v = t • f (probe τ b (φ i) x v) := by
  have hy := graph_zero τ b φ sep unit good f orth s x y ht
  have hf := (smul_eq_zero.mp (h.symm.trans hy)).resolve_left hs
  refine ⟨by rw [hf, smul_zero, hy], ?_⟩
  intro i v
  have hz : probe τ b (φ i) y v = 0 := by simp [hy]
  have hh := (smul_eq_zero.mp ((ht i v).symm.trans hz)).resolve_left hs
  rw [hh, smul_zero, hz]

theorem common_tests
    (sep : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (unit : (1 : Module.End F V) ∈ Submodule.span F (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (f g : Module.End F V) (hf : ∀ i, τ (f * b i) = 0) (hg : ∀ i, τ (g * b i) = 0)
    (s t : F) (hs : s ≠ 0) (z : Quad V)
    (h : z ∈ lagrangian f g s) (ht : ∀ i v, checkVec τ b φ i v z ∈ lagrangian f g s) :
    z ∈ lagrangian f g t ∧ ∀ i v, checkVec τ b φ i v z ∈ lagrangian f g t := by
  obtain ⟨a,c⟩ := change_label τ b φ sep unit good f hf s t hs z.1.1 z.1.2
    h.1 (fun i v => (ht i v).1)
  obtain ⟨d,e⟩ := change_label τ b φ sep unit good g hg (-s) (-t) (neg_ne_zero.mpr hs)
    z.2.2 z.2.1 h.2 (fun i v => (ht i v).2)
  exact ⟨⟨a,d⟩,fun i v => ⟨c i v,e i v⟩⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A marked isometry between two homology lattices commuting with the
explicit integral tests can only identify equal labels. -/
theorem trace_rigidity
    (sep : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (unit : (1 : Module.End F V) ∈ Submodule.span F (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (f g : Module.End F V) (nf : f ≠ 0)
    (hf : ∀ i, τ (f * b i) = 0) (hg : ∀ i, τ (g * b i) = 0)
    (ambient base : AddSubgroup W) (red : W → Quad V)
    (B : LinearMap.BilinForm ℝ W) (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : ∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite)
    (m : ℕ) (hm : 2 < m) (den r q : ℤ) (bezout : r * den + q * (m : ℤ) = 1)
    (surj : ∀ z, ∃ x ∈ ambient, red x = z)
    (zero : ∀ x ∈ base, x ∈ ambient ∧ red x = 0)
    (test : I → V → W → W)
    (stable : ∀ i v x, x ∈ ambient → test i v x ∈ ambient)
    (compatible : ∀ i v x, x ∈ ambient →
      red (test i v x) = checkVec τ b φ i v (red x))
    (L : F → Set W)
    (model : ∀ t x, x ∈ L t ↔ x ∈ ambient ∧ red x ∈ lagrangian f g t)
    (s t : F) (hs : s ≠ 0) (ht : t ≠ 0)
    (u : W →ₗ[ℝ] W) (isom : ∀ x y, B (u x) (u y) = B x y)
    (level : ∀ x ∈ ambient, ∃ y ∈ base, den • (u x - x) = (m : ℤ) • y)
    (maps : ∀ x, u x ∈ L t ↔ x ∈ L s)
    (comm : ∀ i v x, test i v (u x) = u (test i v x)) :
    s = t := by
  let Δ : F → Set W := fun a => {x | x ∈ L a ∧ ∀ i v, test i v x ∈ L a}
  have transfer (a c : F) (ha : a ≠ 0) : Δ a ⊆ Δ c := by
    rintro x ⟨h,hx⟩
    obtain ⟨h1,h2⟩ := (model _ _).mp h
    have hz (i : I) (v : V) : checkVec τ b φ i v (red x) ∈ lagrangian f g a := by
      rw [← compatible i v x h1]
      exact ((model _ _).mp (hx i v)).2
    obtain ⟨hc,hw⟩ := common_tests τ b φ sep unit good f g hf hg a c ha _ h2 hz
    refine ⟨(model _ _).mpr ⟨h1,hc⟩, fun i v => (model _ _).mpr ⟨stable _ _ _ h1,?_⟩⟩
    rw [compatible _ _ _ h1]
    exact hw i v
  have same : Δ s = Δ t := Set.Subset.antisymm (transfer _ _ hs) (transfer _ _ ht)
  have inv (x : W) : u x ∈ Δ s ↔ x ∈ Δ s := by
    conv_lhs => rw [same]
    simp only [Δ, Set.mem_ofPred_eq, comm, maps]
  have lower : (base : Set W) ⊆ Δ s := by
    intro x hx
    obtain ⟨hx',hz⟩ := zero x hx
    refine ⟨(model _ _).mpr ⟨hx',?_⟩, fun i v => (model _ _).mpr ⟨stable _ _ _ hx',?_⟩⟩
    · simp [hz, lagrangian]
    · rw [compatible _ _ _ hx', hz]
      simp [checkVec, lagrangian]
  have upper : Δ s ⊆ (ambient : Set W) := fun _ h => ((model _ _).mp h.1).1
  have fixed := intermediate_rigidity B positive base ambient spans finite m hm den r q
    bezout u isom level (Δ s) lower upper inv
  apply distinct f g nf
  ext z
  obtain ⟨x,hx,rfl⟩ := surj z
  have hh := (maps x).symm
  rw [fixed, model, model, and_iff_right hx, and_iff_right hx] at hh
  exact hh

#print axioms common_tests
#print axioms trace_rigidity
end Coleman.TraceTest
