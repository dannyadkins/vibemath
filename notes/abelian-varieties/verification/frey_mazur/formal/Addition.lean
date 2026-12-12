import frey_mazur.formal.EvenSections

set_option autoImplicit false
noncomputable section
namespace Coleman.Addition
open Constancy Frames EvenSections Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ} {S : Series p}

structure Formula (S : Series p) (b : Y → Y → ℂ) : Prop where
  nz : ∀ x y, b x y ≠ 0
  h0 : b 0 0 = 1
  prod : ∀ i j : S.I, ∃ (r : ℕ) (f g : Fin r → S.J), ∀ x y : Y,
    b x y * S.X (x+y) i * S.X (x-y) j = ∑ k, S.W x (f k) * S.W y (g k)

theorem cancel {f g : E → ℂ} {x : E} (d : DifferentiableAt ℂ g x) (n : g x ≠ 0)
    (e : DifferentiableAt ℂ (fun z => f z * g z) x) : DifferentiableAt ℂ f x := by
  apply (e.mul (d.inv n)).congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually_ne n] with z hz
  simp only [Pi.mul_apply,Pi.inv_apply,mul_assoc,mul_inv_cancel₀ hz,mul_one]

variable (H : Formula S b)
include H

set_option maxHeartbeats 600000 in
theorem dif (x y : E) (i j : S.I) :
    DifferentiableAt ℂ (fun z : E × E =>
      corrected b p S.G x y z.1 z.2 *
      (S.G (x+y) (z.1+z.2) * S.X (p (z.1+z.2)) i *
      (S.G (x-y) (z.1-z.2) * S.X (p (z.1-z.2)) j))) (x,y) := by
  obtain ⟨r,f,g,h⟩ := H.prod i j
  let a := fun (k : Fin r) (z : E × E) =>
    S.G x z.1 ^ 2 * S.W (p z.1) (f k) * (S.G y z.2 ^ 2 * S.W (p z.2) (g k))
  have d : DifferentiableAt ℂ (∑ k, a k) (x,y) := by
    apply DifferentiableAt.sum
    intro k _
    exact ((S.sectionW (f k) x).comp (f := Prod.fst) (x,y) differentiableAt_fst).mul
      ((S.sectionW (g k) y).comp (f := Prod.snd) (x,y) differentiableAt_snd)
  apply d.congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  simp only [Finset.sum_apply,corrected,map_add,map_sub]
  calc
    _ = (b (p z.1) (p z.2) * S.X (p z.1+p z.2) i * S.X (p z.1-p z.2) j) *
        (S.G x z.1 ^ 2 * S.G y z.2 ^ 2) := by field_simp [S.nz]
    _ = _ := by
      rw [h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      unfold a
      ring

set_option maxHeartbeats 600000 in
theorem corrected_dif (x y : E) :
    DifferentiableAt ℂ (fun z : E × E => corrected b p S.G x y z.1 z.2) (x,y) := by
  let i := S.ν (p (x+y))
  let j := S.ν (p (x-y))
  have a : DifferentiableAt ℂ (fun z : E × E => z.1+z.2) (x,y) := by fun_prop
  have c : DifferentiableAt ℂ (fun z : E × E => z.1-z.2) (x,y) := by fun_prop
  have l := (S.sectionX i (x+y)).comp (x,y) a
  have m := (S.sectionX j (x-y)).comp (x,y) c
  apply cancel (l.mul m) _ (dif H x y i j)
  simp only [Pi.mul_apply,Function.comp_apply,i,j,S.unit,mul_one]
  exact mul_ne_zero (S.nz _ _) (S.nz _ _)

def bundle (H : Formula S b) : Bundle p b where
  G := S.G
  nz := S.nz
  norm := S.origin
  neg := S.neg
  dif := corrected_dif H
  nzb := H.nz
  h0 := H.h0
  near := S.near
  base := ⟨fun y => S.X y (S.ν 0), by simp [S.unit], S.sectionX _⟩
  separates := S.sep

#print axioms dif
#print axioms corrected_dif
#print axioms bundle
end Coleman.Addition
end
