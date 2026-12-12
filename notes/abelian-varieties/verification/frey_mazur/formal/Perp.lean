import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
noncomputable section
namespace Coleman.Perp
variable {H : Type} [AddCommGroup H] [Finite H] {n : ℕ}

theorem bound (hn : 0 < n) {I : Type} [Finite I] (f : I → H →+ ZMod n)
    (inj : Function.Injective f) : Nat.card I ≤ Nat.card H := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite I
  let g : I → Multiplicative H →* ℂ :=
    fun x => (ZMod.stdAddChar.compAddMonoidHom (f x)).toMonoidHom
  have hi : Function.Injective g := by
    intro x y e
    apply inj
    ext z
    exact ZMod.injective_stdAddChar (DFunLike.congr_fun e (Multiplicative.ofAdd z))
  have h := ((linearIndependent_monoidHom (Multiplicative H) ℂ).comp g hi).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_multiplicative] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- The right annihilator of U under e. -/
def perp (e : H →+ H →+ ZMod n) (U : AddSubgroup H) : AddSubgroup H where
  carrier := {x | ∀ y ∈ U, e y x = 0}
  add_mem' {x y} hx hy z hz := by rw [map_add,hx z hz,hy z hz,add_zero]
  zero_mem' y _ := map_zero _
  neg_mem' {x} hx z hz := by rw [map_neg,hx z hz,neg_zero]

theorem self (hn : 0 < n) (e : H →+ H →+ ZMod n)
    (nd : ∀ x, (∀ y, e x y = 0) → x = 0)
    (U : AddSubgroup H) (iso : ∀ x ∈ U, ∀ y ∈ U, e x y = 0)
    (size : Nat.card U ^ 2 = Nat.card H) (x : H) :
    x ∈ U ↔ ∀ y ∈ U, e y x = 0 := by
  let P := perp e U
  let f : U → (H ⧸ P) →+ ZMod n := fun t =>
    QuotientAddGroup.lift P (e t.val) (fun _ h => h t.val t.property)
  have inj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply nd
    intro y
    have eq : e t.val y = e u.val y := DFunLike.congr_fun h (QuotientAddGroup.mk' P y)
    rw [map_sub,AddMonoidHom.sub_apply,eq,sub_self]
  have ub := bound hn f inj
  have le : Nat.card P ≤ Nat.card U := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card U from Nat.card_pos)
    rw [← pow_two,size,P.card_eq_card_quotient_mul_card_addSubgroup]
    exact Nat.mul_le_mul_right _ ub
  have sub : (U : Set H) ⊆ (P : Set H) := fun _ h y hy => iso y hy _ h
  have eq := (P : Set H).toFinite.eq_of_subset_of_card_le sub le
  change x ∈ (U : Set H) ↔ x ∈ (P : Set H)
  rw [eq]

#print axioms bound
#print axioms self
end Coleman.Perp
end
