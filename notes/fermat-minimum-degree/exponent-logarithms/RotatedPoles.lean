import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace FermatRotatedPoles

theorem highWindow (p s R j l r i t : Int)
    (budget : 2*R+s+3 ≤ p) (hs : s ≤ r) (hr : r ≤ R)
    (hl : 2 ≤ l) (hi : 0 ≤ i ∧ i ≤ r-l) (ht : 0 ≤ t ∧ t ≤ j-l) :
    s ≤ r+i+t ∧ r+i+t-(p+1) < j-s ∧
    s < p+l-r-i+t ∧ p+l-r-i+t-(p+1) < j-s := by omega

theorem lowWindow (s j l r i t : Int) (hs : s ≤ r)
    (hi : r ≤ i ∧ i ≤ l-1) (ht : 0 ≤ t ∧ t ≤ j-l) :
    s ≤ i+t ∧ i+t ≤ j-1 ∧ 0 ≤ l-1-i+t ∧ l-1-i+t < j-s := by omega

theorem threeMissing (p s j B : Int) (hs : 3 ≤ s) (hp : 3*s+3 ≤ p)
    (hc : 3*B+14 ≤ p) (hj : j ≤ 2*s-3) :
    j ≤ p-5-B ∧ j-s ≤ s-3 ∧ 0 ≤ s-3 ∧ s-1 ≤ p := by omega

theorem phase (q r : Int) (hq : q % 3 = (2*r)%3 ∨ q % 3 = (-1-2*r)%3) :
    (q%3 = 1 ↔ r%3 = 2) := by omega

theorem columnDegrees (d s E : Int) (h : E = 2*d-s-3) :
    (s+3-2) + (E+6) = 2*(d+2) ∧ (s+3-1) + (E+3) = 2*(d+1) := by omega

theorem determinantOrders (d : Int) :
    3*(d+2)-(d+2)-(d+1) = d+3 ∧ 2*(d+1)-(d+1) = d+1 := by omega

theorem hexagonCount (H : Int) :
    (H+1)^3-H^3 = 3*H*(H+1)+1 := by ring

theorem hexagon (i j k H : Int) (hi : 0 ≤ i ∧ i ≤ H)
    (hj : 0 ≤ j ∧ j ≤ H) (hk : 0 ≤ k ∧ k ≤ H)
    (hz : i = 0 ∨ j = 0 ∨ k = 0) :
    -H ≤ i-k ∧ i-k ≤ H ∧ -H ≤ j-k ∧ j-k ≤ H ∧
    min (min (i-k) (j-k)) 0 = -k := by omega

theorem width (p H d : Int) (h : 0 ≤ H) (small : 3*H*(H+1) ≤ d+2)
    (hp : d+3 < p) : 2*H < p := by nlinarith

theorem threeBounds (p s R d H : Int) (s0 : 16002 ≤ s) (par : s%2 = 0)
    (d0 : s + 4 ≤ 2*d) (d1 : d ≤ R-s+1) (h : H = 2*d-s+3)
    (budget : 2*R+s+3 ≤ p) (hcount : d+3 ≤ 3*H*(H+1)) :
    H ≥ 53 ∧ 2*d ≥ s+50 ∧ R ≥ 24027 ∧ p ≥ 64059 := by
  have h0 : H ≥ 53 := by
    by_contra! hc
    have h1 : H ≤ 51 := by omega
    have h2 : 7 ≤ H := by omega
    nlinarith
  omega

theorem twoBounds (p s R d H : Int) (s0 : 16004 ≤ s) (par : s%2 = 0)
    (d0 : s + 4 ≤ 2*d) (d1 : d ≤ R-s+1) (h : H = 2*d-s)
    (budget : 2*R+s+5 ≤ p) (hcount : d+1 < (H+1)^2) :
    H ≥ 90 ∧ 2*d ≥ s+90 ∧ R ≥ 24050 ∧ p ≥ 64109 := by
  have h0 : H ≥ 90 := by
    by_contra! hc
    have h1 : H ≤ 88 := by omega
    have h2 : 4 ≤ H := by omega
    nlinarith
  omega

section
variable {K : Type*} [Field K]

def det (x y z a b c i j k : K) : K :=
  x*(b*k-c*j) - y*(a*k-c*i) + z*(a*j-b*i)

theorem changeColumn (x y z a b c i j k u v : K) :
    det (x+u*y+v*z) y z (a+u*b+v*c) b c (i+u*j+v*k) j k = det x y z a b c i j k := by
  unfold det
  ring

theorem atPole (y z b c i j k : K) : det 0 y z 0 b c i j k = i * (y*c-z*b) := by
  unfold det
  ring

theorem rotateFrequency (x y z ρ : K) (h : ρ^2+ρ+1 = 0) :
    x + ρ*y + ρ^2*z = x-z+ρ*(y-z) := by
  linear_combination z*h

theorem residueTest (ρ a b : K) (h : ρ^2+ρ+1 = 0) (ha : a ≠ 0)
    (avoid : ρ ≠ -a/b) : ρ^2*b+ρ*a ≠ 0 := by
  intro he
  have hr : ρ ≠ 0 := by
    intro h0
    simp [h0] at h
  have hb : a+ρ*b = 0 := by
    apply (mul_eq_zero.mp (show ρ*(a+ρ*b) = 0 by linear_combination he)).resolve_left hr
  have hb' : b ≠ 0 := by
    intro ht
    simp [ht, ha] at hb
  apply avoid
  apply (eq_div_iff hb').mpr
  linear_combination hb

end
end FermatRotatedPoles
