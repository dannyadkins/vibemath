import frey_mazur.formal.Coherence
import frey_mazur.formal.Perp

set_option autoImplicit false
noncomputable section
namespace Coleman.Values
variable {n m : ℕ}

/-- The common target for all levels. -/
abbrev W := UnitAddCircle

def embed (hn : 0 < n) : ZMod n →+ W :=
  let _ := NeZero.of_gt hn
  ZMod.toAddCircle

theorem inj (hn : 0 < n) : Function.Injective (embed hn) := by
  let _ := NeZero.of_gt hn
  exact ZMod.toAddCircle_injective n

theorem onto (hn : 0 < n) {x : W} (h : n • x = 0) :
    ∃ z : ZMod n, embed hn z = x := by
  let _ := NeZero.of_gt hn
  obtain ⟨a,_,ha⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp h
  refine ⟨a,?_⟩
  rw [embed,ZMod.toAddCircle_natCast]
  rwa [mul_one] at ha

theorem reduce (hn : 0 < n) (hm : 0 < m) (z : ZMod (m*n)) :
    embed hn (Coherence.reduce n m z) = m • embed (Nat.mul_pos hm hn) z := by
  let _ := NeZero.of_gt hn
  let _ := NeZero.of_gt (Nat.mul_pos hm hn)
  have e : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← ZMod.natCast_zmod_val z,map_natCast,embed,embed,ZMod.toAddCircle_natCast,
    ZMod.toAddCircle_natCast,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul,
    ← mul_div_assoc,mul_div_mul_left _ _ e]

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def bilinear (hn : 0 < n) (f : X →+ Y →+ W) (h : ∀ (x : X) y, n • f x y = 0) :
    X →+ Y →+ ZMod n where
  toFun x := {
    toFun y := (onto hn (h x y)).choose
    map_zero' := (inj hn) (by rw [(onto hn (h x 0)).choose_spec,map_zero,map_zero])
    map_add' := fun y z => (inj hn) (by
      rw [(onto hn (h x (y+z))).choose_spec,map_add,map_add,
        (onto hn (h x y)).choose_spec,(onto hn (h x z)).choose_spec]) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change (onto hn (h 0 y)).choose = 0
    apply inj hn
    rw [(onto hn (h 0 y)).choose_spec,map_zero,map_zero]
    rfl
  map_add' := by
    intro x z
    apply AddMonoidHom.ext
    intro y
    change (onto hn (h (x+z) y)).choose = (onto hn (h x y)).choose + (onto hn (h z y)).choose
    apply inj hn
    rw [(onto hn (h (x+z) y)).choose_spec,map_add,AddMonoidHom.add_apply,map_add,
      (onto hn (h x y)).choose_spec,(onto hn (h z y)).choose_spec]

theorem eval (hn : 0 < n) (f : X →+ Y →+ W) (h : ∀ (x : X) y, n • f x y = 0)
    (x : X) (y : Y) : embed hn (bilinear hn f h x y) = f x y :=
  (onto hn (h x y)).choose_spec

#print axioms onto
#print axioms reduce
#print axioms eval
end Coleman.Values
end
