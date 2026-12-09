import ContactDiscriminant
import CriticalResidues
import Mathlib.Algebra.Polynomial.Taylor

namespace FermatPlaneContact

open MvPolynomial FermatContactDiscriminant

/-- A linear dependence of the two Jacobian rows gives an arithmetic contact
when its value at a test lift has a nonzero first digit. Both coordinates
may vary, and the residue field need not be the prime field. -/
theorem plane_contact {A k : Type*} [CommRing A] [CommRing k] (ρ : A →+* k)
    (J : Ideal A) (x w : Fin 2 → A) (red : ∀ i, ρ (x i) = ρ (w i))
    (F G : MvPolynomial (Fin 2) A) (fJ : eval x F ∈ J) (gJ : eval x G ∈ J)
    (l m U : A) (q : ℤ) (unit : ρ U ≠ 0)
    (grad : ∀ i, ρ (l * eval w (pderiv i F) + m * eval w (pderiv i G)) = 0)
    (digit : l * eval w F + m * eval w G - (q:A)*U ∈ (RingHom.ker ρ)^2) :
    Contact (RingHom.ker ρ) J q 2 := by
  let M := RingHom.ker ρ
  obtain ⟨a,b,df,ha,hb⟩ := FermatCriticalResidues.divided_differences_of_map ρ w x red F
  obtain ⟨c,d,dg,hc,hd⟩ := FermatCriticalResidues.divided_differences_of_map ρ w x red G
  have dx (i : Fin 2) : x i-w i ∈ M := by
    change ρ (x i-w i) = 0
    rw [map_sub,red,sub_self]
  have h₀ : l*a+m*c ∈ M := by
    change ρ (l*a+m*c) = 0
    simpa only [map_add,map_mul,ha,hc] using (grad 0)
  have h₁ : l*b+m*d ∈ M := by
    change ρ (l*b+m*d) = 0
    simpa only [map_add,map_mul,hb,hd] using (grad 1)
  have diff : (l*eval x F+m*eval x G)-(l*eval w F+m*eval w G) ∈ M^2 := by
    rw [show (l*eval x F+m*eval x G)-(l*eval w F+m*eval w G) =
        (x 0-w 0)*(l*a+m*c)+(x 1-w 1)*(l*b+m*d) by linear_combination l*df + m*dg,
      pow_two]
    exact (M*M).add_mem (Ideal.mul_mem_mul (dx 0) h₀) (Ideal.mul_mem_mul (dx 1) h₁)
  have total := (M^2).add_mem diff digit
  have atX := J.add_mem (J.mul_mem_left l fJ) (J.mul_mem_left m gJ)
  refine ⟨U,unit,Submodule.mem_sup.mpr ⟨_,(M^2).neg_mem total,_,atX,?_⟩⟩
  ring

/-- A simple residue parameter admits a lift satisfying its defining
polynomial modulo the square of the center, inside the original ring. -/
theorem parameter_lift {A k : Type*} [CommRing A] [Field k] (ρ : A →+* k)
    (onto : Function.Surjective ρ) (f : Polynomial A) (t : A)
    (van : ρ (f.eval t) = 0) (simple : ρ (f.derivative.eval t) ≠ 0) :
    ∃ τ : A, ρ τ = ρ t ∧ f.eval τ ∈ (RingHom.ker ρ)^2 := by
  obtain ⟨v,hv⟩ := onto (ρ (f.derivative.eval t))⁻¹
  let M := RingHom.ker ρ
  let δ := -(f.eval t*v)
  have hd : δ ∈ M := by change ρ (-(f.eval t*v)) = 0; simp [van]
  have corr : 1-f.derivative.eval t*v ∈ M := by
    change ρ (1-f.derivative.eval t*v) = 0
    simp [hv,simple]
  refine ⟨t+δ,by rw [map_add,show ρ δ = 0 from hd,add_zero],?_⟩
  obtain ⟨c,expansion⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add t δ
  rw [← expansion,show c*δ^2 + f.derivative.eval t*δ + f.eval t =
      c*δ^2 + f.eval t*(1-f.derivative.eval t*v) by dsimp [δ]; ring]
  apply (M^2).add_mem ((M^2).mul_mem_left _ (Ideal.pow_mem_pow hd 2))
  rw [pow_two]
  exact Ideal.mul_mem_mul (show f.eval t ∈ M from van) corr

#print axioms plane_contact
#print axioms parameter_lift
end FermatPlaneContact
