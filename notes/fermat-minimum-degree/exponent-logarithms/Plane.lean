import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Action.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace FermatFullPlane
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Adjusting by a global kernel element attains a specified local lift. -/
theorem lift (D : G →+ G) (d : H →+ H) (f : G →+ H)
    (eq : ∀ g, f (D g) = d (f g))
    (detect : ∀ g h, f g = d h → ∃ x, D x = g)
    (ker : ∀ h, d h = 0 → ∃ x, D x = 0 ∧ f x = h)
    (g : G) (h : H) (hh : f g = d h) :
    ∃ x, D x = g ∧ f x = h := by
  obtain ⟨x,rfl⟩ := detect g h hh
  obtain ⟨y,hy,fy⟩ := ker (h-f x) (by rw [map_sub, ← eq, hh, sub_self])
  exact ⟨y+x,by rw [map_add,hy,zero_add],by rw [map_add,fy,sub_add_cancel]⟩

theorem div_many (D : G →+ G) (d : H →+ H) (f : G →+ H)
    (one : ∀ g h, f g = d h → ∃ x, D x = g ∧ f x = h)
    (n : ℕ) (g : G) (h : H) (hh : f g = d^[n] h) :
    ∃ x, D^[n] x = g ∧ f x = h := by
  induction n generalizing g with
  | zero => exact ⟨g,rfl,hh⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hh
    obtain ⟨y,hy,fy⟩ := one _ _ hh
    obtain ⟨x,hx,fx⟩ := ih y fy
    exact ⟨x,by rw [Function.iterate_succ_apply',hx,hy],fx⟩

theorem multiplicity (g k N l : ℕ) (hg : 5 ≤ g) (hk : g-1 ≤ k)
    (hN : g+2 ≤ N) (hl : l+2 ≤ N) : 2*g-2-l < k*(N-1-l) := by
  have ht : 1 ≤ k := by omega
  have h := Nat.mul_le_mul_right (N-2-l) ht
  rw [show N-1-l=N-2-l+1 by omega,Nat.mul_add, Nat.mul_one]
  simp only [one_mul] at h
  omega

theorem precision (r l a b : ℕ) (hr : 2 ≤ r)
    (hl : 2 ≤ l) (ha : a ≤ l-2) (hb : b ≤ l-1) : r+a+b < l*r := by
  have h := Nat.mul_le_mul_left (l-1) hr
  rw [Nat.sub_mul l 1 r,one_mul] at h
  omega

#print axioms lift
#print axioms div_many
#print axioms multiplicity
#print axioms precision
end FermatFullPlane
