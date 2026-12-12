import frey_mazur.formal.Weight

set_option autoImplicit false
noncomputable section
namespace Coleman.Theta
open Phase Cube Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {P : Type} [AddCommGroup P]
    {F : Type} [Field F] [Algebra F ℂ]

structure Lift (p : E →+ Y) (i : P →+ Y) (β : P → P → F) where
  H : Kernel E
  r : E → ℂ
  nz : ∀ x, r x ≠ 0
  twist : ∀ x, p x = 0 → H.Twist r x
  law : Law r p i (fun x y => algebraMap F ℂ (β x y))
  detect : ∀ x, x ≠ 0 → ∃ (a : Y → ℂ) (t : ℂ),
    Differentiable ℂ (fun z => r z * a (p z)) ∧ r (t • x) * a (p (t • x)) ≠ r 0 * a (p 0)

namespace Lift
variable {p : E →+ Y} {i : P →+ Y} {β : P → P → F} (D : Lift p i β)

theorem even (x : E) (hx : p x = 0) : D.r (-x) = D.r x := by
  have o : p 0 = i 0 := by rw [map_zero,map_zero]
  have h := D.law 0 x 0 0 o (hx.trans (map_zero i).symm)
  have k := D.law 0 0 0 0 o o
  simp only [zero_add,zero_sub,sub_zero] at h k
  have e : algebraMap F ℂ (β 0 0) * D.r 0 ^ 2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (D.nz 0))
    simpa only [sq,one_mul] using k.symm
  rw [e,one_mul,sq] at h
  exact mul_left_cancel₀ (D.nz x) h

theorem positive [TopologicalSpace Y] [CompactSpace Y] (hp : IsOpenQuotientMap p)
    (hc : Continuous (fun z => (D.H.B z z).re)) (x : E) (hx : x ≠ 0) :
    0 < (D.H.B x x).re := by
  obtain ⟨a,t,d,h⟩ := D.detect x hx
  apply Weight.positive D.H p hp hc _ d _ x t h
  intro y hy
  apply Weight.shift D.H D.r D.nz (D.twist y hy) (D.even y hy)
  intro z
  rw [map_add,hy,add_zero,D.twist y hy z]
  ring

theorem compare {u v : E} {x y : P} (hu : p u = i x) (hv : p v = i y)
    (hb : ∀ s t, β s t ≠ 0) (k : ℕ) :
    quotient D.r u v k = algebraMap F ℂ (term β x y k) := by
  rw [Cube.compute D.r p i _ D.nz (fun s t => (map_ne_zero (algebraMap F ℂ)).mpr (hb s t)) D.law hu hv]
  exact (natural (γ := fun a b => algebraMap F ℂ (β a b)) (algebraMap F ℂ)
    (AddMonoidHom.id P) (fun _ _ => rfl) x y k).symm

#print axioms even
#print axioms positive
#print axioms compare
end Lift
end Coleman.Theta
end
