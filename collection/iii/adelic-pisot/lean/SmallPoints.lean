import Universal
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Card

/-! The constant-field argument for a doubly transitive parameter.
The arithmetic hypotheses are expressed as statements about actions. -/
namespace SmallPoints
open Uniformity.Universal
variable {G X A R : Type*} [Group G] [MulAction G X] [Group A] [Group R]

def double (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d

theorem move (h : double G X) (q : G →* A) {n : G} (hn : q n = 1)
    {x : X} (hm : x ≠ n • x) (a b : X) :
    ∃ u : G, q u = 1 ∧ u • a = b := by
  by_cases he : a = b
  · exact ⟨1,map_one q, by rw [one_smul,he]⟩
  obtain ⟨g,ha,hb⟩ := h _ _ _ _ hm he
  refine ⟨g * n * g⁻¹,by simp [hn],?_⟩
  rw [← ha,mul_smul,inv_smul_smul,mul_smul,hb]

variable [Fintype X] [Fintype A]
theorem collision (h : double G X) (q : G →* A)
    (large : Fintype.card A < Fintype.card X - 1) {x y : X} (xy : x ≠ y) :
    ∃ n : G, q n = 1 ∧ n • x = x ∧ y ≠ n • y := by
  classical
  let U := {z : X // ¬ z = x}
  have ha : ∀ z : U, ∃ g : G, g • x = x ∧ g • y = z.val :=
    fun z => h x y x z.val xy (Ne.symm z.property)
  choose g hg eg using ha
  have bad : ¬ Function.Injective (fun z => q (g z)) := by
    intro inj
    have ic := Fintype.card_le_of_injective _ inj
    have hc : Fintype.card U = Fintype.card X - 1 := by
      unfold U
      rw [Fintype.card_subtype_compl (fun a => a = x)]
      simp
    exact Nat.not_lt_of_ge (hc ▸ ic) large
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨z,w,eq,ne⟩ := bad
  refine ⟨(g z)⁻¹ * g w,by simp [eq],?_,?_⟩
  · rw [mul_smul,hg,inv_smul_eq_iff,hg]
  · intro ey
    apply ne
    apply Subtype.ext
    have hh := congrArg (fun c => g z • c) ey
    simpa only [mul_smul,smul_inv_smul,eg] using hh

theorem transitive (h : double G X) (q : G →* A)
    (large : Fintype.card A < Fintype.card X - 1) {x y : X} (xy : x ≠ y)
    (θ : G →* R) (ab : ∀ g h, q g = 1 → q h = 1 → Commute (θ g) (θ h))
    (a b : X) : ∃ n : G, θ n = 1 ∧ n • a = b := by
  obtain ⟨n,hn,hx,hy⟩ := collision h q large xy
  obtain ⟨u,hu,eu⟩ := move h q hn hy x y
  refine move h θ (n:=u⁻¹ * n * u * n⁻¹) ?_ (x:=x) ?_ a b
  · rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_assoc (θ u)⁻¹,
      (ab n u hn hu).eq,inv_mul_cancel_left,mul_inv_cancel]
  · intro eq
    rw [mul_smul,inv_smul_eq_iff.mpr hx.symm,mul_smul,mul_smul,eu] at eq
    exact hy (eu.symm.trans (eq_inv_smul_iff.mp eq))

theorem recover (h : double G X) (q : G →* A)
    (large : Fintype.card A < Fintype.card X - 1) {x y : X} (xy : x ≠ y)
    (θ : G →* R) (ab : ∀ g h, q g = 1 → q h = 1 → Commute (θ g) (θ h))
    (W E : Subgroup R) (S : Set R)
    (hE : E = Subgroup.normalClosure S)
    (action : ∀ g : R, ∃ w ∈ W, ∀ a ∈ E, g*a*g⁻¹ = w*a*w⁻¹)
    (evals : ∀ a ∈ S, ∃ σ τ : G,
        Commute (θ σ) (θ τ) ∧ a * θ τ ∈ W ∧ θ (σ * τ * σ⁻¹) ∈ W)
    (fiber : ∀ g : G, g • x = x → ∃ e ∈ E, e * θ g ∈ W)
    (decomp : ∀ r : R, ∃ e ∈ E, ∃ g : G, r = e * θ g) :
    W = ⊤ := by
  have incl := twoPlaces θ W E S hE action evals
  apply top_unique
  intro r _
  obtain ⟨e,he,g,rfl⟩ := decomp r
  obtain ⟨n,hn,ne⟩ := transitive h q large xy θ ab (g • x) x
  obtain ⟨f,hf,hw⟩ := fiber (n*g) (by rw [mul_smul,ne])
  rw [map_mul,hn,one_mul] at hw
  exact W.mul_mem (incl he) (by simpa using W.mul_mem (W.inv_mem (incl hf)) hw)

#print double
#check transitive
#check recover
#print axioms move
#print axioms collision
#print axioms transitive
#print axioms recover
end SmallPoints
