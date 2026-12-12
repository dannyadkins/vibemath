import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatShifted

theorem range (s p g : ℤ) (hp : 47 ≤ p) (hg : p = 2*g+1)
    (hs : 3*s ≤ p-3) : s+4 ≤ g-3 := by omega

theorem plus_wrap (s R i k l t p : ℤ)
    (hi : i ≤ R) (hk : k ≤ i-l) (hl : 2 ≤ l) (ht : t ≤ s+3-l)
    (hp : 2*R ≤ p-9) : i+k+t-(p+1) < s-3 := by omega

theorem reflected_low (i s l t : ℤ)
    (hs : 6 ≤ s) (hi : s ≤ i) (ht : t ≤ s+3-l) :
    l-1-i+t < s-3 := by omega

theorem reflected_high (s R i k l t p : ℤ)
    (hR : s+3 ≤ p-2*R) (hi : i ≤ R)
    (hk : k ≤ i-l) (hl : 2 ≤ l) (ht : 0 ≤ t) :
    s < p+l-i-k+t := by omega

variable {K G : Type*} [Field K] [Group G]

/-- Detection after applying a coefficient functional to an equivariant cochain. -/
theorem identify (f χ : G → K) (τ : G)
    (hχ : ∀ a b, χ (a*b) = χ a + χ b) (hτ : χ τ = 1)
    (add : ∀ a b, f (a*b) = f a + f b)
    (detect : ∀ g : G → K, (∀ a b, g (a*b) = g a + g b) →
      g τ = 0 → (∃ c : K, ∀ a, g a = f a - c*χ a) → ∀ a, g a = 0) :
    ∀ a, f a = f τ * χ a := by
  have hv := detect (fun a => f a - f τ * χ a)
    (by intro a b; rw [hχ,add]; ring)
    (by rw [hτ,mul_one,sub_self]) ⟨f τ, fun _ => rfl⟩
  exact fun a => sub_eq_zero.mp (hv a)

theorem third (e b h : K) (hb : b ≠ 0)
    (he : e+e = -1) (hz : b^2 + 2*h*b + 2*e*b^2 = 0)
    (ht : (2:K) ≠ 0) : h = 0 := by
  have hh : 2*b*h = 0 := by linear_combination hz - b^2*he
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero ht hb)

theorem regulator (e r A B C : K)
    (ha : A ≠ 0) (hb : B ≠ 0) (hC : C = -e-r)
    (h : A*B + e*B*A = -B*A*r) : C = 1 := by
  have hh : A*B*(C-1) = 0 := by linear_combination A*B*hC - h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero ha hb))

#print axioms range
#print axioms plus_wrap
#print axioms reflected_low
#print axioms reflected_high
#print axioms identify
#print axioms third
#print axioms regulator
end FermatShifted
