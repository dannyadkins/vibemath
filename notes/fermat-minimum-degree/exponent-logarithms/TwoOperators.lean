import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatTwoOperators

/-- x,y are D(U),D(V) and a,b are D(-U),D(-V) in additive notation.
    c,d are D(UV),D(U/V). Use both signs of the slope before halving. -/
theorem two {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (w : V → V → E) (wl : ∀ x y z, w (x+y) z = w x z + w y z)
    (wr : ∀ x y z, w x (y+z) = w x y + w x z)
    (alt : ∀ x y, w x y = -w y x) (x y a b c d : V) :
    let aux := fun t =>
      w x (y+b) + w (x+a) y - w (x+a) (y+b) - (w x y + w x y)
         + w (x+a) t + w t (y+b)
    aux c + aux d =
      (w x (c+d) - w y (c+d) - (w x y + w x y))
      + (w a (c+d) - w b (c+d) - (w a b + w a b)) := by
  dsimp
  simp only [wl, wr]
  rw [alt c y, alt c b, alt d y, alt d b]
  abel

variable {K : Type*} [Field K]

theorem duplication (x : K) (hx : x ≠ 0) :
    2-x^2-1/x^2 = (2-x-1/x)*(2-(-x)-1/(-x)) := by
  field_simp
  ring

/-- The orientation reversal in passing from the long exterior
    coordinate c to the actual coefficient x. -/
theorem rescale (m n f h d c x : K)
    (hn : n ≠ 0) (hm : m ≠ 0) (h4 : (4:K) ≠ 0)
    (hd : d = f*h) (hx : x = -(n*m/4)*(1/h)*c) (hh : h ≠ 0) :
    f*c = -(4*d/(n*m))*x := by
  rw [hd,hx]
  field_simp

/-- With the divided right side normalized to one, any other solution
    of the homogeneous augmented problem is its scalar multiple. -/
theorem ordinary {K X Y : Type*} (op : X → Y)
    (inj : Function.Injective op) (base : X) (scaleX : K → X → X)
    (scaleY : K → Y → Y) (lin : ∀ a x, op (scaleX a x) = scaleY a (op x))
    (x : X) (t : K) (h : op x = scaleY t (op base)) :
    x = scaleX t base := by
  apply inj
  exact h.trans (lin _ _).symm

/-- A left-null witness for inconsistency forces the last coordinate
    to vanish on every solution. -/
theorem exceptional {X Y : Type*} (op : X → Y) (scale : K → Y → Y)
    (b : Y) (w : Y → K) (killed : ∀ x, w (op x) = 0)
    (hom : ∀ a, w (scale a b) = a * w b) (bad : w b ≠ 0)
    (t : K) (x : X) (h : op x = scale t b) :
    t = 0 ∧ op x = scale 0 b := by
  have hw : t * w b = 0 := by rw [← hom, ← h, killed]
  have ht := (mul_eq_zero.mp hw).resolve_right bad
  exact ⟨ht, by rw [h,ht]⟩

#print axioms two
#print axioms duplication
#print axioms rescale
#print axioms ordinary
#print axioms exceptional
end FermatTwoOperators
