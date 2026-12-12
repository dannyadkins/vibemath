import frey_mazur.formal.Peak
import frey_mazur.formal.Dimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Coefficients
open Sampling
variable {F R S : Type} [Field F] [CommRing R] [CommRing S] {g d : ℕ}

abbrev Array (F : Type) (g d : ℕ) := (Fin (g+1) → Fin d) → F

def expr (κ : F →+* R) (a : Array F g d) (w : Fin (g+1) → R) :=
  ∑ α, κ (a α) * ∏ j, w j ^ (α j).val

theorem apply (κ : F →+* R) (a : Array F g d) (w : Fin (g+1) → R)
    (φ : R →+* S) :
    φ (expr κ a w) = expr (φ.comp κ) a (φ ∘ w) := by
  simp [expr,map_sum,map_prod]

theorem descend (F : Type) [Field F] [Algebra F ℂ] (c : Coeff g d) (hc : c ≠ 0) :
    ∃ a : Array F g d, a ≠ 0 ∧ ∀ w : Fin (g+1) → F,
      (∑ α, c α * ∏ j, (algebraMap F ℂ (w j)) ^ (α j).val) = 0 →
      expr (RingHom.id F) a w = 0 := by
  obtain ⟨α,hα⟩ : ∃ α, c α ≠ 0 := by
    by_contra! e
    exact hc (funext e)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero F hα
  refine ⟨f ∘ c,fun e => hf (congrFun e α),?_⟩
  intro w hw
  rw [show expr (RingHom.id F) (f ∘ c) w = f (∑ α, c α * ∏ j,
      (algebraMap F ℂ (w j)) ^ (α j).val) from ?_,hw,map_zero]
  unfold expr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [show (∏ j, (algebraMap F ℂ (w j)) ^ (β j).val) =
    algebraMap F ℂ (∏ j, w j ^ (β j).val) by simp [map_prod],
    mul_comm (c β),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rfl

#print axioms apply
#print axioms descend

open MvPolynomial

def degrees (α : Fin (g+1) → Fin d) : Fin (g+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (α j).val)

theorem degrees_eq {α β : Fin (g+1) → Fin d} : degrees α = degrees β ↔ α = β := by
  constructor
  · intro h
    have k := Finsupp.equivFunOnFinite.symm.injective h
    exact funext fun j => Fin.ext (congrFun k j)
  · exact congrArg _

theorem nonzero (a : Array F g d) (ha : a ≠ 0) :
    expr C a X ≠ (0 : MvPolynomial (Fin (g+1)) F) := by
  classical
  have p : expr C a X = ∑ α, monomial (degrees α) (a α) := by
    unfold expr
    apply Finset.sum_congr rfl
    intro α _
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
    simp [degrees]
  intro e
  rw [p] at e
  apply ha
  funext α
  have k := congrArg (fun p : MvPolynomial (Fin (g+1)) F => p.coeff (degrees α)) e
  change a α = 0
  simpa [coeff_sum,coeff_monomial,degrees_eq] using k

theorem more {n : ℕ} (a : Array F g d) (ha : a ≠ 0)
    (l : g+1 ≤ n) :
    expr C a (fun j => X (Fin.castLE l j)) ≠ (0 : MvPolynomial (Fin n) F) := by
  have k := (rename_injective (R := F) (Fin.castLE l) (Fin.castLE_injective l)).ne (nonzero a ha)
  simpa [expr,map_sum,map_prod] using k

#print axioms nonzero
#print axioms more
end Coleman.Coefficients
end
