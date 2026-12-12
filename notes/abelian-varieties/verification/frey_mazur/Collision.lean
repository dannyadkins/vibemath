import frey_mazur.Hyperbolic
import frey_mazur.PointInput
import frey_mazur.IntermediateRigidity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! From the supplied point count to a collision outside the short algebra.
The hypotheses below exhibit the geometric objects still needed in an
application to homology. The reduction map is used only on the ambient
lattice p⁻¹T, viewed as a subset of the rational vector space W. -/
namespace Coleman
open Module UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial IntermediateField UniformBombieriLang.BirationalTypes

section Uniform
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {N σ : ℕ}

structure AffineData (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (N σ : ℕ) where
  size : N ≤ σ
  t : Set K
  independent : AlgebraicIndepOn ℚ id t
  field : IntermediateField (adjoin ℚ t) K
  degree : Module.rank (adjoin ℚ t) field ≤ σ
  X : Set (Fin N → K)
  equations : CutOutInWeight σ X
  general : ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L),
    (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType K (adjoin K (Set.range ξ))

theorem image_bound (input : UniformBombieriLang.Statement) (data : AffineData K N σ)
    {I : Type*} [Fintype I] (f : I → Fin N → K)
    (rational : ∀ i, f i ∈ points (data.field : Set K) data.X)
    (inj : Function.Injective f) : Fintype.card I ≤ ack 23 (σ + 1) := by
  have h := input.2.2 K σ N data.size data.t data.independent data.field data.degree
    data.X data.equations data.general
  have h' := Set.encard_le_encard_of_injOn (s := Set.univ)
    (f := f) (t := points (data.field : Set K) data.X) (fun i _ => rational i) inj.injOn
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h'
  exact ENat.natCast_le_natCast.mp (h'.trans h)

end Uniform

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable {W I : Type*} [AddCommGroup W] [Module ℝ W] {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {N σ : ℕ}

/-- An identification gives a linear isometry respecting the common marking
after clearing a denominator coprime to the auxiliary level.
Isometries from the candidate short algebra commute with the lifted tests.
For p above the point bound, an identification violating commutation exists. -/
theorem outside_short_algebra
    (input : UniformBombieriLang.Statement) (data : AffineData K N σ)
    (large : ack 23 (σ + 1) < p - 1)
    (C : Subalgebra (ZMod p) (Module.End (ZMod p) V))
    (f g e d : Module.End (ZMod p) V)
    (hf : Corner C f e) (hg : Corner C g d)
    (ambient base : AddSubgroup W) (red : W → Quad V)
    (B : LinearMap.BilinForm ℝ W) (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : ∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite)
    (m : ℕ) (hm : 2 < m) (den r q : ℤ) (bezout : r * den + q * (m : ℤ) = 1)
    (surj : ∀ z, ∃ x ∈ ambient, red x = z)
    (zero : ∀ x ∈ base, x ∈ ambient ∧ red x = 0)
    (test : I → W → W) (res : I → ↥C) (lift : Function.Surjective res)
    (idtest : ∃ i, ∀ x, test i x = x)
    (stable : ∀ i x, x ∈ ambient → test i x ∈ ambient)
    (compatible : ∀ i x, x ∈ ambient → red (test i x) = diag (res i).val (red x))
    (point : (ZMod p)ˣ → Fin N → K)
    (rational : ∀ t, point t ∈ points (data.field : Set K) data.X)
    (L : (ZMod p)ˣ → Set W)
    (model : ∀ t x, x ∈ L t ↔ x ∈ ambient ∧ red x ∈ lagrangian f g (t : ZMod p))
    (marked : (W ≃ W) → Prop)
    (transport : ∀ s t, point s = point t →
      ∃ a : W ≃ W, marked a ∧ ∀ x, a x ∈ L t ↔ x ∈ L s)
    (isometry : ∀ a, marked a → ∃ u : W →ₗ[ℝ] W, (∀ x, a x = u x) ∧
      (∀ x y, B (u x) (u y) = B x y) ∧
      ∀ x ∈ ambient, ∃ y ∈ base, den • (u x - x) = (m : ℤ) • y) :
    ∃ s t, point s = point t ∧ s ≠ t ∧ ∃ a : W ≃ W, marked a ∧
      (∀ x, a x ∈ L t ↔ x ∈ L s) ∧ ¬ ∀ i x, test i (a x) = a (test i x) := by
  have hinj : ¬ Function.Injective point := by
    intro inj
    have h := image_bound input data point rational inj
    rw [Fintype.card_units, ZMod.card] at h
    exact (Nat.not_le.mpr large) h
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨s,t,hst,hsne⟩ := hinj
  obtain ⟨a,ha,hL⟩ := transport s t hst
  refine ⟨s,t,hst,hsne,a,ha,hL,?_⟩
  intro hcomm
  let Δ : Set W := {x | x ∈ ambient ∧
    (e (red x).1.1 = 0 ∧ (red x).1.2 = 0) ∧ (d (red x).2.2 = 0 ∧ (red x).2.1 = 0)}
  have common : ∀ u x, (∀ i, test i x ∈ L u) ↔ x ∈ Δ := by
    intro u x
    change _ ↔ x ∈ ambient ∧ _
    rw [← common_core C f g e d hf hg (u : ZMod p) u.ne_zero (red x)]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := idtest
      have hx : x ∈ ambient := ((model u x).mp (by rw [← hj x]; exact h j)).1
      refine ⟨hx, ?_⟩
      intro c hc
      obtain ⟨i,hi⟩ := lift ⟨c,hc⟩
      have hh := ((model u _).mp (h i)).2
      rw [compatible i x hx, hi] at hh
      exact hh
    · rintro ⟨hx,h⟩ i
      exact (model u _).mpr ⟨stable i x hx, by rw [compatible i x hx]; exact h _ (res i).property⟩
  have lower : (base : Set W) ⊆ Δ := by
    intro x hx
    obtain ⟨h1,h2⟩ := zero x hx
    exact ⟨h1, by simp [h2]⟩
  obtain ⟨u, hu, hB, hlevel⟩ := isometry a ha
  have hstable := preserves_common test L Δ common a s t hL hcomm
  have hid := intermediate_rigidity B positive base ambient spans finite m hm den r q
    bezout u hB hlevel Δ lower (fun _ hx => hx.1) (by simpa only [hu] using hstable)
  have hfix (x : W) : a x = x := (hu x).trans (hid x)
  have hfg : f ≠ 0 := by
    intro h
    apply hf.outside
    simp [h]
  apply hsne
  apply Units.ext
  apply distinct f g hfg
  ext z
  obtain ⟨x,hx,rfl⟩ := surj z
  have hh := (hL x).symm
  rw [hfix, model, model, and_iff_right hx, and_iff_right hx] at hh
  exact hh

#print axioms outside_short_algebra
end Coleman
