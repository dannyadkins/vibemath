import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.Ring

/- The one-endpoint argument. A tangent is supplied separately for each
   finite list of constants. The residue field need not equal the initial
   field. The comparison theorem and construction of the tangent are inputs. -/
set_option autoImplicit false
open Polynomial
namespace PeriodTangent

variable {K L F : Type*} [Field K] [Field L] [Field F]

/-- On the polynomial coordinates at q, the chosen tangent fixes each
    coefficient. Values and first derivatives of all original relations
    vanish there. No preservation of nonvanishing is assumed. -/
structure Tangent (K L F : Type*) [Field K] [Field L] [Field F] [Algebra K L] (x : L) where
  val : K[X] →+* F
  diff : K[X] →+ F
  constant : ∀ c, diff (C c) = 0
  product : ∀ p q, diff (p*q) = diff p * val q + val p * diff q
  relations : ∀ p, aeval x p = 0 → val p = 0 ∧ diff p = 0

variable [Algebra K L] {x : L}

theorem Tangent.chain (T : Tangent K L F x) (p : K[X]) :
    T.diff p = T.val (derivative p) * T.diff X := by
  induction p using Polynomial.induction_on with
  | C c => simp [T.constant]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, add_mul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, T.product, derivative_mul, derivative_X,
        mul_one, map_add, ih]
    simp only [map_mul T.val]
    ring

/-- Coprimality of a minimal polynomial and its derivative suffices
    even though the evaluation fields at p and q are different. -/
theorem Tangent.rigid [CharZero K] (T : Tangent K L F x)
    (hx : IsAlgebraic K x) : T.diff X = 0 := by
  have sep := (minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hx)).separable
  obtain ⟨u,v,eq⟩ := sep
  obtain ⟨hv,hd⟩ := T.relations _ (minpoly.aeval K x)
  rw [T.chain] at hd
  refine (mul_eq_zero.mp hd).resolve_left ?_
  intro h
  have hc := congrArg T.val eq
  rw [map_add, map_mul, map_mul, hv, h, mul_zero, mul_zero, zero_add, map_one] at hc
  exact zero_ne_one hc

/-- The upper-right coordinate of the logarithmic differential is a
    nonzero translation, and the marked logarithm is constant. -/
def Moving (K L F : Type*) [Field K] [Field L] [Field F] [Algebra K L] (x : L) : Prop :=
  ∃ (T : Tangent K L F x) (dZ θ : F), dZ = 0 ∧ (dZ - T.diff X / T.val X) / θ ≠ 0

theorem transcendental [CharZero K] (h : Moving K L F x) : Transcendental K x := by
  intro hx
  obtain ⟨T,dZ,θ,hz,ht⟩ := h
  exact ht (by rw [hz,T.rigid hx, zero_div, sub_zero, zero_div])

/-- A polynomial relation over an arbitrarily generated field already
    has all its coefficients over one finite subset of the generators. -/
theorem finite_support (S : Set L)
    (h : IsAlgebraic (IntermediateField.adjoin K S) x) :
    ∃ t : Finset L, (t : Set L) ⊆ S ∧ IsAlgebraic (IntermediateField.adjoin K (t : Set L)) x := by
  classical
  let A := IntermediateField.adjoin K S
  obtain ⟨p,hp,he⟩ := h
  let g := p.map (algebraMap A L)
  have hg : ∀ a : L, a ∈ g.coeffs → ∃ t : Finset L, (t : Set L) ⊆ S ∧
      a ∈ IntermediateField.adjoin K (t : Set L) := by
    intro a ha
    have hm : g ∈ lifts (algebraMap A L) := (mem_lifts _).mpr ⟨p,rfl⟩
    obtain ⟨b,rfl⟩ := (lifts_iff_coeffs_subset_range _).mp hm ha
    exact IntermediateField.exists_finset_of_mem_adjoin b.property
  choose! t ht hm using hg
  let u := g.coeffs.biUnion t
  let B := IntermediateField.adjoin K (u : Set L)
  have hB : g ∈ lifts (algebraMap B L) := by
    apply (lifts_iff_coeffs_subset_range _).mpr
    intro a ha
    have sub : (t a : Set L) ⊆ (u : Set L) :=
      fun b hb => Finset.mem_biUnion.mpr ⟨a,ha,hb⟩
    exact ⟨⟨a, IntermediateField.adjoin.mono K _ _ sub (hm a ha)⟩,rfl⟩
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hB
  refine ⟨u, ?_, q, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,hab⟩ := Finset.mem_biUnion.mp ha
    exact ht b hb hab
  · intro hq0
    have hne : g ≠ 0 := Polynomial.map_ne_zero hp
    exact hne (by rw [← hq,hq0,Polynomial.map_zero])
  · change aeval x (q : B[X]) = 0
    rw [aeval_def, ← eval_map, hq]
    exact (eval_map _ _).trans ((aeval_def _ _).symm.trans he)

/-- One endpoint and arbitrarily many available constants. The comparison
    input only needs to handle a finite selection at any one time. -/
theorem over_generators [CharZero L] (S : Set L)
    (h : ∀ t : Finset L, (t : Set L) ⊆ S →
      Moving (IntermediateField.adjoin K (t : Set L)) L F x) :
    Transcendental (IntermediateField.adjoin K S) x := by
  intro hx
  obtain ⟨t,ht,ha⟩ := finite_support S hx
  exact transcendental (h t ht) ha

#print axioms Tangent.chain
#print axioms Tangent.rigid
#print axioms transcendental
#print axioms finite_support
#print axioms over_generators
end PeriodTangent
