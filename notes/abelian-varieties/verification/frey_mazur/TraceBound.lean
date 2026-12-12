import frey_mazur.Collision
import frey_mazur.TraceCollision
import frey_mazur.TraceWitness

/-! The only external point-count assumption is the Count conjunct.
The geometric hypotheses encode test reduction, the definition of the
homology lattices, rational marked quotients and their transports.
Neither a primitive corner nor a residual commutant lift is assumed. -/
namespace Coleman.TraceTest
open Module UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.UniformPoints.PointBounds

variable {p : ℕ} [Fact p.Prime] {V J I W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype J] [DecidableEq J]
  [AddCommGroup W] [Module ℝ W]
  {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {N σ : ℕ}

theorem trace_collision
    (input : Count) (data : AffineData K N σ)
    (large : ack 23 (σ + 1) < p - 1)
    (E : Submodule (ZMod p) (Module.End (ZMod p) V)) [FiniteDimensional (ZMod p) E]
    (proper : Fintype.card J < Module.finrank (ZMod p) E)
    (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)
    (b : J → Module.End (ZMod p) V)
    (φ : I → V →ₗ[ZMod p] ZMod p)
    (sep : ∀ y, (∀ i, φ i y = 0) → y = 0)
    (unit : (1 : Module.End (ZMod p) V) ∈ Submodule.span (ZMod p) (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (adj : Module.End (ZMod p) V → Module.End (ZMod p) V)
    (adjOrth : ∀ f ∈ E, (∀ i, τ (f * b i) = 0) → ∀ i, τ (adj f * b i) = 0)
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
    (L : Module.End (ZMod p) V → ZMod p → Set W)
    (model : ∀ f ∈ E, ∀ t x, x ∈ L f t ↔ x ∈ ambient ∧ red x ∈ lagrangian f (adj f) t)
    (point : Module.End (ZMod p) V → (ZMod p)ˣ → Fin N → K)
    (rational : ∀ f ∈ E, ∀ t, point f t ∈ points (data.field : Set K) data.X)
    (marked : Module.End (ZMod p) V → (ZMod p)ˣ → (ZMod p)ˣ → (W →ₗ[ℝ] W) → Prop)
    (transport : ∀ f ∈ E, ∀ s t, point f s = point f t →
      ∃ u, marked f s t u ∧ (∀ x, u x ∈ L f t ↔ x ∈ L f s) ∧
      (∀ x y, B (u x) (u y) = B x y) ∧
      ∀ x ∈ ambient, ∃ y ∈ base, den • (u x - x) = (m : ℤ) • y) :
    ∃ f ∈ E, f ≠ 0 ∧ (∀ i, τ (f * b i) = 0) ∧
      ∃ s t, point f s = point f t ∧ s ≠ t ∧ ∃ u, marked f s t u ∧
        ¬ ∀ i v x, test i v (u x) = u (test i v x) := by
  obtain ⟨f,hf,nf,orth⟩ := perpendicular_witness E τ b proper
  have hinj : ¬ Function.Injective (point f) := by
    intro inj
    have h := input K σ N data.size data.t data.independent data.field data.degree
      data.X data.equations data.general
    have h' := Set.encard_le_encard_of_injOn (s := Set.univ)
      (f := point f) (t := points (data.field : Set K) data.X)
      (fun i _ => rational f hf i) inj.injOn
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_units, ZMod.card] at h'
    exact (Nat.not_le.mpr large) (ENat.natCast_le_natCast.mp (h'.trans h))
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨s,t,eq,ne⟩ := hinj
  obtain ⟨u,hu,maps,isom,level⟩ := transport f hf s t eq
  refine ⟨f,hf,nf,orth,s,t,eq,ne,u,hu,?_⟩
  intro comm
  apply ne
  exact Units.ext (trace_rigidity τ b φ sep unit good f (adj f) nf orth (adjOrth f hf orth)
    ambient base red B positive spans finite m hm den r q bezout surj zero test stable
    compatible (L f) (model f hf) s t s.ne_zero t.ne_zero u isom level maps comm)

#print axioms trace_collision
end Coleman.TraceTest
