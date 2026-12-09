import Mathlib.Tactic

namespace FermatConicDegreeGap

/-- At a single height-one break every other coefficient left of the unit
lies strictly above the terminal Newton edge. Zero coefficients may be omitted. -/
theorem terminal_edge (n r j v : ℕ) (hgap : 2*r < n) (hj : j < n)
    (hne : j ≠ r) (hv : 1 ≤ v) (hbefore : j < r → 2 ≤ v) :
    n-j < (n-r)*v := by
  by_cases h : j < r
  · have htwo := Nat.mul_le_mul_left (n-r) (hbefore h)
    omega
  · have hone := Nat.mul_le_mul_left (n-r) hv
    omega

/-- A factor assembled from local branches of total small degree at most B
and of large degree at least L cannot have degree strictly between B and L. -/
theorem global_gap (small large d B L : ℕ) (hs : small ≤ B)
    (hl : large = 0 ∨ L ≤ large) (hd : d = small+large) :
    d ≤ B ∨ L ≤ d := by omega

/-- The rank-three conic in the one exceptional residue class has a
coordinate-free symmetric equation in the chart (x,y,-1). -/
theorem symmetric_conic {K : Type*} [CommRing K] (x y : K) :
    6*(x^2-x+1+(1-x)*(x+y-1))+(x+y-1)^2 =
      (x+y-1)^2-6*(x*y-x-y) := by ring

/-- The first two jets at a quadratic center after the two tangency
conditions have fixed the linear part of the conic. -/
theorem first_jet {K : Type*} [CommRing K] (a b t D d : K)
    (hb : D*b = a-a^2-d) :
    -2*D*b + (t-a)*a + (1-t)*a = 2*d-a*(1-a) := by
  linear_combination -2 * hb

theorem second_jet {K : Type*} [CommRing K] (a b c t D : K)
    (hc : D*c = (1-2*a)*b) :
    -3*D*c + 2*(t-a)*b - b*a + (1-t)*b = (3*a+t-2)*b := by
  linear_combination -3 * hc

theorem quadratic_trace {K : Type*} [CommRing K] (a z t : K)
    (h : 3*a+t=2) (hconj : 3*(1-a)+z=2) : z+t=1 := by
  linear_combination h + hconj

theorem quadratic_norm {K : Type*} [CommRing K] (z q : K)
    (h : 3*(z-q)=(2*z-1)*(1+z)) (hq : z^2=z-q) : q=1 := by
  linear_combination -h - 2*hq

/-- Taking the conjugate of the square root clears the last denominator at
the symmetric quadratic center. This is an identity over the integers. -/
theorem differential_norm {K : Type*} [CommRing K] (u d : K) :
    (-3-2*u+(1-4*d)*u^2)*(1+2*d*u)^2+3*(1+(1-2*d)*u)^2 =
      -4*(6*d-1)*u*(1+u+d*u^2)+4*d^2*(1-4*d)*u^4 := by ring

#print axioms first_jet
#print axioms second_jet
#print axioms quadratic_trace
#print axioms quadratic_norm
#print axioms differential_norm
#print axioms terminal_edge
#print axioms global_gap
#print axioms symmetric_conic
end FermatConicDegreeGap
