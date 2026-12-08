module

public import Icosahedral.Group
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From character realizations to irreducibility and exhaustion, using actual complex
representations of mathlib's A₅ and Maschke's theorem. -/
@[expose] public section
namespace Icosahedral
open scoped MonoidAlgebra
open Representation

structure ComplexRep where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  [finiteV : FiniteDimensional ℂ V]
  [nontrivialV : Nontrivial V]
  rep : Representation ℂ A5 V

attribute [instance] ComplexRep.addV ComplexRep.modV ComplexRep.finiteV ComplexRep.nontrivialV

def Realizes (R : ComplexRep) (i : Row) : Prop :=
  ∀ g : A5, R.rep.character g = (character i (classOf g) : ℂ)

private theorem card_A5_nat : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card, order_A5]

private noncomputable instance : Invertible (Nat.card A5 : ℂ) :=
  invertibleOfNonzero (by rw [card_A5_nat]; norm_num)

private instance : NeZero (Nat.card A5 : ℂ) := ⟨by rw [card_A5_nat]; norm_num⟩

/-- The true endomorphism algebra of a representation realizing one of the rows has rank one. -/
theorem endomorphism_rank (R : ComplexRep) (i : Row) (hR : Realizes R i) :
    Module.finrank ℂ (IntertwiningMap R.rep R.rep) = 1 := by
  unfold Realizes at hR
  have hc := R.rep.card_inv_mul_sum_char_mul_char_eq_finrank R.rep
  simp only [hR, classOf_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    group_orthogonality, ↓reduceIte, card_A5_nat] at hc
  norm_num at hc
  exact_mod_cast hc.symm

/-- In characteristic zero a reducible representation has a nonscalar equivariant projection. -/
theorem irreducible_of_endomorphism_rank (R : ComplexRep)
    (he : Module.finrank ℂ (IntertwiningMap R.rep R.rep) = 1) : R.rep.IsIrreducible := by
  let M := R.rep.asModule
  let A := ℂ[A5]
  have : Nontrivial R.rep.asModule := R.rep.asModuleEquiv.toEquiv.nontrivial
  have hdim : Module.finrank ℂ (Module.End A M) = 1 :=
    (IntertwiningMap.equivLinearMapAsModule R.rep R.rep).finrank_eq.symm.trans he
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  refine ⟨fun W => ?_⟩
  obtain ⟨f, hf⟩ := MonoidAlgebra.exists_leftInverse_of_injective W.subtype W.ker_subtype
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : Module.End A M)
    one_ne_zero).1 hdim (W.subtype.comp f)
  have eval (x : M) : z • x = (f x : M) := DFunLike.congr_fun hz x
  by_cases h : z = 0
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have hr : f x = ⟨x, hx⟩ := DFunLike.congr_fun hf ⟨x, hx⟩
    have hzero := eval x
    rw [h, zero_smul, hr] at hzero
    exact (Submodule.mem_bot A).2 hzero.symm
  · right
    apply top_unique
    intro x _
    have hmem := (f (z⁻¹ • x)).property
    rwa [← eval, smul_smul, mul_inv_cancel₀ h, one_smul] at hmem

theorem irreducible_of_character (R : ComplexRep) (i : Row) (hR : Realizes R i) :
    R.rep.IsIrreducible := irreducible_of_endomorphism_rank R (endomorphism_rank R i hR)

private noncomputable def pairing (f h : A5 → ℂ) := ∑ g : A5, f g * h g⁻¹

/-- If the five explicit class functions are realized, they exhaust all complex irreducibles.
The hypotheses only identify traces. They include no simplicity or exhaustion assertion. -/
theorem exhaustive (rows : Row → ComplexRep) (realized : ∀ i, Realizes (rows i) i)
    (X : ComplexRep) [X.rep.IsIrreducible] :
    ∃ i, Nonempty (Representation.Equiv X.rep (rows i).rep) := by
  classical
  unfold Realizes at realized
  by_contra! hn
  have hz (i : Row) : pairing (rows i).rep.character X.rep.character = 0 := by
    have : (rows i).rep.IsIrreducible := irreducible_of_character _ _ (realized i)
    have hh := (rows i).rep.char_orthonormal X.rep
    have hem : ¬ Nonempty (Representation.Equiv X.rep (rows i).rep) := not_nonempty_iff.mpr (hn i)
    simp only [hem, ↓reduceIte, card_A5_nat] at hh
    change (60 : ℂ)⁻¹ * pairing (rows i).rep.character X.rep.character = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  let reg := fun g : A5 => (rows .unit).rep.character g + 3*(rows .adj).rep.character g +
    3*(rows .adj').rep.character g + 4*(rows .tensor).rep.character g + 5*(rows .sym4).rep.character g
  have hr (g : A5) : reg g = if g = 1 then 60 else 0 := by
    simp only [reg, realized]
    have hh := congrArg Complex.ofReal (regular_character (classOf g))
    split_ifs at hh ⊢ <;> simp_all [classOf_identity, Complex.ofReal_add, Complex.ofReal_mul]
  have hzero : pairing reg X.rep.character = 0 := by
    calc
      _ = pairing (rows .unit).rep.character X.rep.character +
        3 * pairing (rows .adj).rep.character X.rep.character +
        3 * pairing (rows .adj').rep.character X.rep.character +
        4 * pairing (rows .tensor).rep.character X.rep.character +
        5 * pairing (rows .sym4).rep.character X.rep.character := by
          simp only [pairing, reg, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro g _
          ring
      _ = 0 := by simp [hz]
  have hpos : 0 < Module.finrank ℂ X.V := Module.finrank_pos
  simp [pairing, hr, ite_mul, Representation.char_one] at hzero
  omega

end Icosahedral
