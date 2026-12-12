import frey_mazur.formal.Quotient

set_option autoImplicit false
noncomputable section
namespace Coleman.Inherited
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {X Y : C} [GrpObj X] (q : Y ⟶ X) [Mono q]
    (m : Y ⊗ Y ⟶ Y) (i : Y ⟶ Y) (e : 𝟙_ C ⟶ Y)
    (hm : m ≫ q = (q ⊗ₘ q) ≫ μ) (hi : i ≫ q = q ≫ ι) (he : e ≫ q = η)

@[instance_reducible] def law : GrpObj Y where
  one := e
  mul := m
  inv := i
  one_mul := by
    rw [← cancel_mono q,Category.assoc,hm,← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      he,Category.id_comp,← leftUnitor_naturality]
    rw [← MonObj.one_mul,← Category.assoc,← id_tensorHom,← tensorHom_id,
      tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]
  mul_one := by
    rw [← cancel_mono q,Category.assoc,hm,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      he,Category.id_comp,← rightUnitor_naturality]
    rw [← MonObj.mul_one,← Category.assoc,← tensorHom_id,← id_tensorHom,
      tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]
  mul_assoc := by
    rw [← cancel_mono q,Category.assoc,Category.assoc,Category.assoc,hm,← tensorHom_id,
      ← id_tensorHom,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
      Category.id_comp,hm]
    have a : ((q ⊗ₘ q) ≫ μ[X]) ⊗ₘ q = ((q ⊗ₘ q) ⊗ₘ q) ≫ (μ[X] ▷ X) := by
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
    have b : q ⊗ₘ ((q ⊗ₘ q) ≫ μ[X]) = (q ⊗ₘ (q ⊗ₘ q)) ≫ (X ◁ μ[X]) := by
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]
    rw [a,b,Category.assoc,Category.assoc,MonObj.mul_assoc,associator_naturality_assoc]
  left_inv := by
    rw [← cancel_mono q,Category.assoc,Category.assoc,hm,he,lift_map_assoc,
      hi,Category.id_comp,GrpObj.lift_comp_inv_left]
  right_inv := by
    rw [← cancel_mono q,Category.assoc,Category.assoc,hm,he,lift_map_assoc,
      hi,Category.id_comp,GrpObj.lift_comp_inv_right]

#print axioms law

end Coleman.Inherited
end
