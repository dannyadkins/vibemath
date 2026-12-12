import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Function.Iterate

namespace FermatFirstDescent
variable {M A B : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]

/-- Image saturation under division, iterated on the specified local lift. -/
theorem down (H : AddSubgroup M) (D : M →+ M)
    (sat : ∀ z, D z ∈ H → z ∈ H)
    (n : ℕ) (z : M) (h : D^[n] z ∈ H) : z ∈ H := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (sat _ h)

/-- Exact equality of logarithms suffices even if local torsion was
not determined in advance. -/
theorem lift_log (H : AddSubgroup M) (D : M →+ M) (L : M →+ A)
    (sat : ∀ z, D z ∈ H → z ∈ H)
    (tors : ∀ z, L z = 0 → ∃ k : ℕ, D^[k] z = 0)
    (n : ℕ) (x z : M) (hx : x ∈ H) (eq : L x = L (D^[n] z)) :
    z ∈ H := by
  obtain ⟨k,hk⟩ := tors (x-D^[n] z) (by rw [map_sub,eq,sub_self])
  have ht := down H D sat k (x-D^[n] z) (by rw [hk]; exact H.zero_mem)
  apply down H D sat n
  simpa only [sub_sub_cancel] using H.sub_mem hx ht

/-- If the current coefficient vanishes in the evaluation quotient,
its multiple of p contributes at least three more deck factors. -/
theorem first_three (H : AddSubgroup M) (D : M →+ M) (L : M →+ A)
    (U : M →+ B)
    (sat : ∀ z, D z ∈ H → z ∈ H)
    (tors : ∀ z, L z = 0 → ∃ k : ℕ, D^[k] z = 0)
    (glob : ∀ z ∈ H, U z = 0) (step : ∀ z, U (D z) = 0)
    (n : ℕ) (x a b c t : M) (hx : x ∈ H)
    (eq : L x = L (D^[n] (a + D (b + D (c + D t)))))
    (pa : U a = 0 → ∃ y, a = D (D (D y)))
    (pb : U b = 0 → ∃ y, b = D (D y)) :
    U a = 0 ∧ U b = 0 ∧ U c = 0 := by
  have h := lift_log H D L sat tors n x _ hx eq
  have ha := glob _ h
  rw [map_add,step,add_zero] at ha
  refine ⟨ha,?_⟩
  obtain ⟨y,rfl⟩ := pa ha
  rw [← map_add] at h
  have h' := sat _ h
  have hb := glob _ h'
  rw [map_add,step,zero_add,map_add,step,add_zero] at hb
  refine ⟨hb,?_⟩
  obtain ⟨z,rfl⟩ := pb hb
  rw [← map_add, ← map_add] at h'
  have hc := glob _ (sat _ h')
  simpa only [map_add,step,zero_add,add_zero] using hc

#print axioms down
#print axioms lift_log
#print axioms first_three
end FermatFirstDescent
