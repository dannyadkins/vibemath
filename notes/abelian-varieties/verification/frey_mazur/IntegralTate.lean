import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.OrderOfElement

namespace Coleman
section Trace
variable {R : Type*} [Ring R]

/-- e and b select the Y and B summands. The element i is the inclusion B → Y.
Use a trace dual representative w of an extension of the trace on i End(B).
The opposite corner b w e gives the retraction, up to a scalar. -/
theorem trace_retraction (e b i w : R) (D : ℕ)
    (T : R →+ ℤ) (cyclic : ∀ x y, T (x * y) = T (y * x))
    (bb : b * b = b) (ei : e * i = i) (ib : i * b = i)
    (rep : ∀ x, b * x = x → x * b = x → T (w * (i * x)) = D • T x)
    (perfect : ∀ z, b * z = z → z * b = z →
      (∀ x, b * x = x → x * b = x → T (z * x) = 0) → z = 0) :
    (b * w * e) * i = D • b := by
  apply sub_eq_zero.mp
  apply perfect
  · rw [mul_sub, mul_smul_comm, bb, ← mul_assoc b (b * w * e) i, ← mul_assoc b (b * w) e,
        ← mul_assoc b b w, bb]
  · rw [sub_mul, smul_mul_assoc, bb, mul_assoc _ i b, ib]
  · intro x hx hxb
    rw [sub_mul, map_sub, smul_mul_assoc, hx, map_nsmul, sub_eq_zero]
    rw [mul_assoc (b * w) e i, ei, mul_assoc b w i, mul_assoc b (w * i) x,
        cyclic b, mul_assoc (w * i) x b, hxb, mul_assoc w i x, rep x hx hxb]

end Trace

/-- At the quotient by the graph, the retraction gives a lift of D times
the torsion map by restriction to the first axis and a change of sign. -/
theorem graph_lift {A B Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
    (q : A × B →+ Y) (r : Y →+ B) (D : ℕ)
    (retract : ∀ b : B, r (q (0,b)) = D • b) (f : A → B) (S : Set A)
    (graph : ∀ x ∈ S, q (x, f x) = 0) :
    ∃ u : A →+ B, ∀ x ∈ S, u x = D • f x := by
  refine ⟨-(r.comp (q.comp (AddMonoidHom.inl A B))), ?_⟩
  intro x hx
  have hz : r (q (x,0)) + r (q (0,f x)) = 0 := by
    rw [← map_add, ← map_add]
    simpa using congrArg r (graph x hx)
  change -r (q (x,0)) = D • f x
  rw [← retract, neg_eq_iff_add_eq_zero]
  exact hz

/-- If the torsion isomorphism lifts after multiplying by D, a vanishing
integral determinant would force n to divide D^(2g). -/
theorem determinant_test (n D g : ℕ) (d u : ℤ) (hD : 0 < D)
    (large : D ^ (2*g) < n) (hu : IsCoprime u (n : ℤ))
    (cong : (n : ℤ) ∣ d - D ^ (2*g) * u) : d ≠ 0 := by
  intro h
  rw [h, zero_sub, dvd_neg] at cong
  have hdiv := hu.symm.dvd_of_dvd_mul_right cong
  have hnat : n ∣ D ^ (2*g) := by exact_mod_cast hdiv
  exact (Nat.not_le.mpr large) (Nat.le_of_dvd (pow_pos hD _) hnat)

/-- A positive-dimensional kernel contains a point of exact order n.
Already an injection on n-torsion rules this out unless n divides D.
Here T models the n-torsion and j its inclusion in the geometric points. -/
theorem kernel_order_test {T A B : Type*}
    [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    (j : T →+ A) (f : T →+ B) (u : A →+ B) (n D : ℕ)
    (inj : Function.Injective f)
    (lift : ∀ x, u (j x) = D • f x)
    (obstruction : ¬ n ∣ D) :
    ∀ x, addOrderOf x = n → u (j x) ≠ 0 := by
  intro x hx hz
  apply obstruction
  rw [← hx, addOrderOf_dvd_iff_nsmul_eq_zero]
  apply inj
  rw [map_nsmul, map_zero, ← lift, hz]

#print axioms kernel_order_test
#print axioms trace_retraction
#print axioms graph_lift
#print axioms determinant_test
end Coleman
