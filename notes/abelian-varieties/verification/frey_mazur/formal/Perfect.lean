import frey_mazur.formal.Character
import frey_mazur.formal.Weil
import frey_mazur.formal.Perp

set_option autoImplicit false
noncomputable section
namespace Coleman.Perfect
open AV AV.Power Isotropic Values Radical
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {n : ℕ}

theorem left {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
    (hn : 0 < n) (e : X →+ Y →+ ZMod n) (nd : ∀ y, (∀ x, e x y = 0) → y = 0)
    (same : Nat.card X = Nat.card Y) (x : X) (hx : ∀ y, e x y = 0) : x = 0 := by
  let U := e.ker
  let f : Y → (X ⧸ U) →+ ZMod n := fun y =>
    QuotientAddGroup.lift U (e.flip y) (by
      intro x h
      change e x y = 0
      rw [show e x = 0 from h]
      rfl)
  have inj : Function.Injective f := by
    intro y z h
    apply sub_eq_zero.mp
    apply nd
    intro t
    have k : e t y = e t z := DFunLike.congr_fun h (QuotientAddGroup.mk' U t)
    rw [map_sub,k,sub_self]
  have le : Nat.card X ≤ Nat.card (X ⧸ U) := same.le.trans (Perp.bound hn f inj)
  have mono := (QuotientAddGroup.mk'_surjective U).bijective_of_nat_card_le le
  apply mono.1
  rw [map_zero]
  change (x : X ⧸ U) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddMonoidHom.ext hx

variable [NumberField K] {a : Radical.Form A} (Q : a.Quotient)

theorem equal (q : A.Hom B) (h : Cover q) (hn : 0 < n) :
    Nat.card (A.torsion n) = Nat.card (B.torsion n) := by
  obtain ⟨fin,sur⟩ := h.1
  have e : A.dim = B.dim := congrArg (fun v : WithBot ℕ∞ => (v.unbotD 0).toNat)
    (dimension_finite_surjective (raw q).hom.hom.left)
  rw [(Uniformization.torsion A n hn).2,(Uniformization.torsion B n hn).2,e]

theorem finite (A : AV K) (hn : 0 < n) : Finite (A.torsion n) := by
  let _ := NeZero.of_gt hn
  exact Finite.of_surjective _ (Uniformization.torsion A n hn).1.some.surjective

theorem perfect (hn : 0 < n) (x : A.torsion n)
    (h : ∀ z, Character.pair Q hn x z = 0) : x = 0 := by
  let _ := finite A hn
  let _ := finite Q.obj hn
  exact left hn (Character.pair Q hn) (Character.nd Q hn) (equal Q.q Q.cover hn) x h

#print axioms left
#print axioms equal
#print axioms perfect
end Coleman.Perfect
end
