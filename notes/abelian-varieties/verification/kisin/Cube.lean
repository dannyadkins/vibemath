import kisin.Symmetric
import Mathlib.Tactic.FinCases

/-!
The symmetric cube with its actual upper and lower arrows. In the
monomial basis the two arrows generate all matrix units, starting
from the corner given by the third power of the upper arrow.
-/
namespace IntegralFrobenius.Cube
open Matrix Filtered FrobeniusCycle Surface
variable {k : Type*} [Field k]

def X (k : Type*) [Field k] : Mat k := single 0 1 1 + single 1 2 2 + single 2 3 3
def Y (k : Type*) [Field k] : Mat k := single 1 0 3 + single 2 1 2 + single 3 2 1
def H (k : Type*) [Field k] : Mat k :=
  single 0 0 3 + single 1 1 1 + single 2 2 (-1) + single 3 3 (-3)
def element (a b c : k) := a • H k + b • X k + c • Y k

theorem rigid (two : (2 : k) ≠ 0) (a b c : k)
    (sq : element a b c * element a b c = 0) : element a b c = 0 := by
  have e (i j : Idx) := congrArg (fun z : Mat k => z i j) sq
  have upper := e 0 2
  have lower := e 3 1
  have middle := e 1 1
  simp [Matrix.mul_apply,Fin.sum_univ_four,element,H,X,Y,single] at upper lower
  have hb : b = 0 := by simpa [mul_eq_zero,two] using upper
  have hc : c = 0 := by simpa [mul_eq_zero,two] using lower
  have ha : a = 0 := by
    simpa [hb,hc,Matrix.mul_apply,Fin.sum_univ_four,element,H,single] using middle
  simp [ha,hb,hc,element]

private theorem product {D x y : Mat k} (hx : preserves D x)
    (hy : preserves D y) : preserves D (x*y) := by
  unfold preserves at *
  calc
    _ = D * (x * D * (y * D)) := by rw [mul_assoc x D,hy,mul_assoc x y]
    _ = _ := by rw [← mul_assoc D,hx,mul_assoc x D,hy,mul_assoc x y]

private theorem scale {D x : Mat k} (hx : preserves D x) (a : k) :
    preserves D (a • x) := by
  unfold preserves at *
  rw [smul_mul_assoc,mul_smul_comm,hx]

private theorem normalize {D : Mat k} {i j : Idx} {a : k}
    (ha : a ≠ 0) (hx : preserves D (single i j a)) :
    preserves D (single i j (1 : k)) := by
  simpa [smul_single,ha] using scale hx a⁻¹

theorem generate (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0) (D : Mat k)
    (hx : preserves D (X k)) (hy : preserves D (Y k)) (z : Mat k) : preserves D z := by
  have h03 : preserves D (single 0 3 (1 : k)) := by
    apply normalize (mul_ne_zero two three)
    simpa [X,mul_add,add_mul,single_mul_single_same] using product (product hx hx) hx
  have last (i : Idx) : preserves D (single i 3 (1 : k)) := by
    have h13 : preserves D (single 1 3 (1 : k)) := by
      apply normalize three
      simpa [Y,add_mul,single_mul_single_same] using product hy h03
    have h23 : preserves D (single 2 3 (1 : k)) := by
      apply normalize two
      simpa [Y,add_mul,single_mul_single_same] using product hy h13
    have h33 : preserves D (single 3 3 (1 : k)) := by
      simpa [Y,add_mul,single_mul_single_same] using product hy h23
    fin_cases i
    · exact h03
    · exact h13
    · exact h23
    · exact h33
  have each (i j : Idx) : preserves D (single i j (1 : k)) := by
    have h2 : preserves D (single i 2 (1 : k)) := by
      simpa [Y,mul_add,single_mul_single_same] using product (last i) hy
    have h1 : preserves D (single i 1 (1 : k)) := by
      apply normalize two
      simpa [Y,mul_add,single_mul_single_same] using product h2 hy
    have h0 : preserves D (single i 0 (1 : k)) := by
      apply normalize three
      simpa [Y,mul_add,single_mul_single_same] using product h1 hy
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact last i
  have all (i j : Idx) : preserves D (single i j (z i j)) := by
    simpa [smul_single] using scale (each i j) (z i j)
  unfold preserves at *
  rw [matrix_eq_sum_single z]
  simp only [Finset.sum_mul,Finset.mul_sum,all]

/-- The equations requiring the integral splitting argument. The image is
specified in an eigenbasis, while the filtration is in the original basis. -/
structure Model (P : Mat k →ₗ[k] Mat k) where
  U : Mat k
  V : Mat k
  uv : U * V = 1
  vu : V * U = 1
  adj : ∀ x y, trace (P x * y) = trace (x * P y)
  image : ∀ x, ∃ a b c : k, V * P x * U = element a b c
  upper : ∃ x, V * P x * U = X k
  lower : ∃ x, V * P x * U = Y k

variable {P : Mat k →ₗ[k] Mat k}

private theorem recover (m : Model P) (x : Mat k) :
    m.U * (m.V * x * m.U) * m.V = x := by
  rw [← mul_assoc,← mul_assoc,m.uv,one_mul,mul_assoc,m.uv,mul_one]

private theorem transport (U V D x : Mat k) (inv : U * V = 1)
    (h : preserves D x) : preserves (V * D * U) (V * x * U) := by
  have prod (a b : Mat k) : V*a*U * (V*b*U) = V*(a*b)*U := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (V*a) U,inv,mul_one,mul_assoc V]
  unfold preserves at *
  rw [prod,prod,h]

theorem noSquare (two : (2 : k) ≠ 0) (m : Model P) (x : Mat k)
    (sq : P x * P x = 0) : P x = 0 := by
  obtain ⟨a,b,c,h⟩ := m.image x
  have hs : element a b c * element a b c = 0 := by
    rw [← h,← mul_assoc,← mul_assoc,mul_assoc (m.V * P x) m.U,m.uv,
      mul_one,mul_assoc m.V,sq,mul_zero,zero_mul]
  calc
    _ = _ := (recover m (P x)).symm
    _ = 0 := by rw [h,rigid two a b c hs,mul_zero,zero_mul]

theorem irreducible (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (m : Model P) (D : Mat k) (h : ∀ x, preserves D (P x)) (z : Mat k) :
    preserves D z := by
  obtain ⟨x,hx⟩ := m.upper
  obtain ⟨y,hy⟩ := m.lower
  have g := generate two three (m.V * D * m.U)
    (hx ▸ transport m.U m.V D _ m.uv (h x))
    (hy ▸ transport m.U m.V D _ m.uv (h y)) (m.V * z * m.U)
  have t := transport m.V m.U _ _ m.vu g
  rwa [recover,recover] at t

theorem exclusion {F I : Type*} [Field F] [Fintype I] (v : OrderData F)
    {p e : ℕ} (ram : 2*(e : ℤ) < (p : ℤ)-1) (he : 0 < e)
    (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (a : Equations v p e I P) (m : Model P) : False := by
  have comp := (firstReduction v ram (by omega) a.M a.R a.hM a.hR a.next a.T a.eq
    a.start a.U a.U' a.V a.V' a.hU a.hU' a.hV a.hV' w binary a.B a.c a.defB a.nc
    a.ordc a.diagonal a.red a.rzero a.rpos P a.coeff).2
  exact Symmetric.traceObstruction w binary 0 2 (by decide) (by decide)
    P comp m.adj (noSquare two m) (irreducible two three m _)

#print axioms noSquare
#print axioms irreducible
#print axioms exclusion
#print axioms rigid
#print axioms generate
end IntegralFrobenius.Cube
