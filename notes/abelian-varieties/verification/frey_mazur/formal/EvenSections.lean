import frey_mazur.formal.Frames

set_option autoImplicit false
noncomputable section
namespace Coleman.EvenSections
open Constancy Frames Topology Filter
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y}

structure Series (p : E →+ Y) where
  I : Type
  J : Type
  X : Y → I → ℂ
  W : Y → J → ℂ
  ν : Y → I
  even : ∀ y, X (-y) = X y
  index : ∀ y, ν (-y) = ν y
  unit : ∀ y, X y (ν y) = 1
  first : ∀ y, X y (ν 0) ≠ 0 → ν y = ν 0
  separates : ∀ y, y ≠ 0 → ∃ i, X y i ≠ X 0 i * X y (ν 0)
  domain : ∀ x, ∀ᶠ z in 𝓝 x, X (p z) (ν (p x)) ≠ 0
  one : ∀ x i, DifferentiableAt ℂ (fun z => X (p z) i / X (p z) (ν (p x))) x
  two : ∀ x i, DifferentiableAt ℂ (fun z => W (p z) i / X (p z) (ν (p x)) ^ 2) x

namespace Series
variable (S : Series p)

def G (x z : E) :=
  if S.X (p z) (S.ν (p x)) = 0 then (1 : ℂ) else (S.X (p z) (S.ν (p x)))⁻¹

theorem nz (x z : E) : S.G x z ≠ 0 := by
  unfold G
  split
  · exact one_ne_zero
  · exact inv_ne_zero (by assumption)

theorem normal (x : E) (h : S.ν (p x) = S.ν 0) (z : E) : S.G x z = 1 := by
  unfold G
  rw [h]
  split
  · rfl
  · rw [← S.first (p z) (by assumption),S.unit,inv_one]

theorem origin (z : E) : S.G 0 z = 1 := S.normal 0 (by rw [map_zero]) z

theorem neg (x y : E) : S.G (-x) (-y) = S.G x y := by
  simp only [G,map_neg,S.index,S.even]

theorem near : ∀ᶠ x in 𝓝 0, ∀ z, S.G x z = 1 := by
  filter_upwards [S.domain 0] with x hx
  exact S.normal x (S.first _ (by rwa [map_zero] at hx))

theorem sectionX (i : S.I) : sectionAt p S.G (fun y => S.X y i) := by
  intro x
  apply (S.one x i).congr_of_eventuallyEq
  filter_upwards [S.domain x] with z hz
  simp only [G,ite_eq_right hz,div_eq_mul_inv,mul_comm]

theorem sectionW (i : S.J) (x : E) :
    DifferentiableAt ℂ (fun z => S.G x z ^ 2 * S.W (p z) i) x := by
  apply (S.two x i).congr_of_eventuallyEq
  filter_upwards [S.domain x] with z hz
  simp only [G,ite_eq_right hz,div_eq_mul_inv,inv_pow,mul_comm]

theorem sep (y : Y) (hy : y ≠ 0) :
    ∃ a, sectionAt p S.G a ∧ a 0 = 0 ∧ a y ≠ 0 := by
  obtain ⟨i,hi⟩ := S.separates y hy
  refine ⟨fun v => S.X v i - S.X 0 i * S.X v (S.ν 0),?_,by simp [S.unit],sub_ne_zero.mpr hi⟩
  intro x
  simpa only [mul_sub,mul_left_comm (S.X 0 i)] using!
    (S.sectionX i x).sub ((S.sectionX (S.ν 0) x).const_mul (S.X 0 i))

#print axioms origin
#print axioms near
#print axioms sectionX
#print axioms sectionW
#print axioms sep
end Series
end Coleman.EvenSections
end
