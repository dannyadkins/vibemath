import frey_mazur.CommonLattice
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Coleman
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

abbrev Quad (V : Type*) := (V × V) × (V × V)

/-- The two graphs, with the dual graph written in reverse order. -/
def lagrangian (f g : Module.End k V) (t : k) : Set (Quad V) :=
  {z | z.1.2 = t • f z.1.1 ∧ z.2.1 = (-t) • g z.2.2}

def hyper (b : LinearMap.BilinForm k V) (z w : Quad V) : k :=
  b z.1.1 w.2.1 + b z.1.2 w.2.2 + b z.2.1 w.1.1 + b z.2.2 w.1.2

theorem isotropic (b : LinearMap.BilinForm k V) (f g : Module.End k V)
    (adj : ∀ x y, b (f x) y = b x (g y)) (alt : ∀ x y, b x y = -b y x)
    (t : k) (z w : Quad V) (hz : z ∈ lagrangian f g t) (hw : w ∈ lagrangian f g t) :
    hyper b z w = 0 := by
  have hadj : ∀ x y, b x (f y) = b (g x) y := by
    intro x y
    rw [alt x (f y), adj, alt y (g x), neg_neg]
  rw [hyper, hz.1, hz.2, hw.1, hw.2]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, adj, hadj]
  ring

theorem distinct (f g : Module.End k V) (hf : f ≠ 0) :
    Function.Injective (lagrangian f g) := by
  intro s t h
  by_contra hst
  apply hf
  ext x
  have hx : ((x,s • f x),(0,0)) ∈ lagrangian f g s := ⟨rfl,by simp⟩
  rw [h] at hx
  have he : s • f x = t • f x := hx.1
  have hz : (s - t) • f x = 0 := by rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst)

/-- A primitive column on which the chosen map fails to commute with C. -/
structure Corner (C : Subalgebra k (Module.End k V)) (f e : Module.End k V) : Prop where
  source : ∀ x, f (e x) = f x
  comm : ∀ c ∈ C, ∀ x, e (c x) = c (e x)
  cyclic : ∀ x, e x ≠ 0 → ∀ y, ∃ c ∈ C, c (e x) = e y
  outside : ¬ ∀ c ∈ C, ∀ y, f (c y) = c (f y)

def diag (c : Module.End k V) (z : Quad V) : Quad V :=
  ((c z.1.1, c z.1.2), (c z.2.1, c z.2.2))

theorem common_core (C : Subalgebra k (Module.End k V)) (f g e d : Module.End k V)
    (hf : Corner C f e) (hg : Corner C g d) (t : k) (ht : t ≠ 0) (z : Quad V) :
    (∀ c ∈ C, diag c z ∈ lagrangian f g t) ↔
      (e z.1.1 = 0 ∧ z.1.2 = 0) ∧ (d z.2.2 = 0 ∧ z.2.1 = 0) := by
  rw [← graph_core C f e hf.source hf.comm hf.cyclic hf.outside t ht z.1.1 z.1.2,
      ← graph_core C g d hg.source hg.comm hg.cyclic hg.outside (-t) (neg_ne_zero.mpr ht)
        z.2.2 z.2.1]
  exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩

#print axioms isotropic
#print axioms distinct
#print axioms common_core
end Coleman
