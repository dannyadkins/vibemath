import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatCupTest

/-- After lifting an inconsistent relation, its boundary divided by p
    represents a nonzero class modulo Steinberg boundaries. Here d
    denotes the projected dilogarithm, and W the local exterior form.
    The predicate small models membership in p times the integral ring. -/
theorem detect {A V L : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup L] (p : ℕ) (boundary : A →+ V) (d : A →+ L)
    (W : V → L) (small : L → Prop)
    (vanish : ∀ x, boundary x = 0 → d x = 0)
    (agree : ∀ x, small (d x - W (boundary x)))
    (scale : ∀ z w : L, p • z = p • w → z = w)
    (a : A) (v : V) (b : L)
    (h : boundary a = p • v) (digit : d a = p • b)
    (bad : ¬small (b - W v)) :
    (∃ u, boundary u = p • v) ∧ ¬∃ t, boundary t = v := by
  refine ⟨⟨a,h⟩, ?_⟩
  rintro ⟨t,rfl⟩
  have hz : boundary (a - p • t) = 0 := by
    rw [map_sub, map_nsmul, h, sub_self]
  have hd := vanish _ hz
  rw [map_sub, map_nsmul, digit, sub_eq_zero] at hd
  exact bad (by rw [scale b (d t) hd]; exact agree t)

variable {K : Type*} [Field K]

theorem incompatible (q t : K) (h : 1+q*t=q+t) (hne : q ≠ 1) : t=1 := by
  have H : (q-1)*(t-1)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hne))

/-- The same relative displacement of Teichmüller lifts gives the
    ordinary and twisted Bernoulli congruences. -/
theorem twisted (n s a b : K) (hn : n ≠ 0) (ha : a = n*s)
    (hb : b = 2*s) : b = 2*a/n := by
  rw [ha,hb]
  field_simp

/-- Simplify a mixed coefficient after dividing by p and using Wilson. -/
theorem mixed (Z W z w i j : K)
    (hz : Z = -z) (hw : W = -w)
    (a : K) (ha : a*z*w=1) :
    -a*(W*(z*i)-Z*(w*j)) = i-j := by
  rw [hz,hw]
  linear_combination (i-j)*ha

#print axioms detect
#print axioms incompatible
#print axioms twisted
#print axioms mixed
end FermatCupTest
