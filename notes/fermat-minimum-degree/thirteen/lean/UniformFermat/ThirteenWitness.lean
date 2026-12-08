module

public import UniformFermat.Thirteen
public import UniformFermat.Witness
import UniformFermat.Torsion
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section
namespace UniformFermat.Thirteen

open Polynomial Module

/-- The final deep-cusp obstruction after clearing the odd denominator.
It applies in particular in the ring of 2-adic integers. -/
theorem deep_cusp_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (two_nonunit : ¬ IsUnit (2 : R)) {t h : R} (even_t : (2 : R) ∣ t)
    (residual : t^4 * (16 + t^5*h) = 0) : t = 0 := by
  rcases mul_eq_zero.mp residual with z | z
  · exact pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp z
  · obtain ⟨u,hu⟩ := even_t
    rw [hu] at z
    have eqn : (16 : R) * (1 + 2*u^5*h) = 0 := by linear_combination z
    have factor := (mul_eq_zero.mp eqn).resolve_left (by norm_num)
    exfalso
    apply two_nonunit
    apply isUnit_of_dvd_one
    refine ⟨-(u^5*h), ?_⟩
    linear_combination factor

/-- The sextic residual on the distinguished line gives a non-torsion
Fermat point in a field of degree at most six. -/
theorem minDegree_thirteen_le_six : minDegree 13 (by decide) ≤ 6 := by
  classical
  let f : ℚ[X] := X^6-3*X^5+8*X^4-11*X^3+8*X^2-3*X+1
  have hdeg : f.natDegree = 6 := by dsimp [f]; compute_degree!
  have hf : f ≠ 0 := by intro h; simp [h] at hdeg
  have hnu : ¬ IsUnit f := fun h => by simp [natDegree_eq_zero_of_isUnit h] at hdeg
  obtain ⟨g,hirr,hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf
  let _ : Fact (Irreducible g) := ⟨hirr⟩
  let K := AdjoinRoot g
  let x : K := AdjoinRoot.root g
  have dim : finrank ℚ K ≤ 6 := by
    change finrank ℚ (ℚ[X] ⧸ Ideal.span {g}) ≤ 6
    rw [finrank_quotient_span_eq_natDegree, ← hdeg]
    exact natDegree_le_of_dvd hdvd hf
  have zero : AdjoinRoot.mk g f = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  have root : x^6-3*x^5+8*x^4-11*x^3+8*x^2-3*x+1 = 0 := by
    simp only [f, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at zero
    exact zero
  have hx : x ≠ 0 := by intro h; simp [h] at root
  have hy : 1-x ≠ 0 := by
    intro h
    have h' : x=1 := by linear_combination -h
    norm_num [h'] at root
  have fermat : x^13+(1-x)^13=1 := by
    have h := line_factorization x
    rw [root,mul_zero] at h
    exact sub_eq_zero.mp h
  have ht : ¬IsOfFinOrder x ∨ ¬IsOfFinOrder (1-x) := by
    by_contra! h
    let σ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
    have heq : (σ x)^1 + (σ (1-x))^1 = 1 := by simp
    have q := (torsion_shape (σ.toMonoidHom.isOfFinOrder h.1)
      (σ.toMonoidHom.isOfFinOrder h.2) heq).1
    have quad : x^2-x+1=0 := σ.injective (by simpa using q)
    have z : x*(1-x)=1 := by linear_combination -quad
    have hh := residual_invariant x
    dsimp only at hh
    rw [z,root] at hh
    norm_num at hh
  obtain ⟨d,hd,occurs⟩ := occurs_in_subfield hx hy fermat ht
  exact (Nat.find_min' _ occurs).trans (hd.trans dim)

end UniformFermat.Thirteen
