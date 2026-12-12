import frey_mazur.formal.IntegralForm
import frey_mazur.formal.Cross
import frey_mazur.formal.Radical

set_option autoImplicit false
noncomputable section
namespace Coleman.PeriodForm
open AV AV.Power Model Period Reduction IntegralForm
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} {m n : ℕ}

def select (A : AV K) (n : ℕ) (x : A.Points) : Λ (d A) := by
  classical
  exact if h : ∃ z, Cross.point A n z = x then h.choose else 0

theorem select_spec (hn : 0 < n) (z : Λ (d A)) :
    reduce n (select A n (Cross.point A n z)) = reduce n z := by
  apply (Cross.eq_iff hn _ _).mp
  have e : ∃ v, Cross.point A n v = Cross.point A n z := ⟨z,rfl⟩
  rw [select,dite_eq_left e]
  exact e.choose_spec

def evaluate (A : AV K) (M : Rect (d A) (d A)) (n : ℕ) (x y : A.Points) :=
  frac n (form M (select A n x) (select A n y))

variable (M : Rect (d A) (d A))

theorem value (hn : 0 < n) (x y : Λ (d A)) :
    evaluate A M n (Cross.point A n x) (Cross.point A n y) = frac n (form M x y) :=
  well M hn (select_spec hn x) (select_spec hn y)

theorem change (hm : 0 < m) (hn : 0 < n) {x y : A.Points}
    (hx : (m*n) • x = 0) (hy : n • y = 0) :
    evaluate A M (m*n) x y = evaluate A M n (m • x) y := by
  obtain ⟨u,rfl⟩ := Cross.onto (Nat.mul_pos hm hn) hx
  obtain ⟨v,rfl⟩ := Cross.onto hn hy
  have e : Cross.point A (m*n) (m • v) = Cross.point A n v := by
    rw [map_nsmul,Cross.mul hm hn]
  rw [Cross.mul hm hn,value M hn,← e,value M (Nat.mul_pos hm hn),
    IntegralForm.mul,frac_mul hm]

theorem bounded (hn : 0 < n) {y : A.Points} (hy : n • y = 0)
    (h : ∀ x, n • x = 0 → evaluate A M n x y = 0) :
    M.det.natAbs • y = 0 := by
  obtain ⟨v,rfl⟩ := Cross.onto hn hy
  have k := ann M hn (y := v) (fun x => by
    rw [← value M hn x v]
    exact h _ (Cross.killed hn x))
  rw [← map_nsmul]
  exact ((Cross.eq_iff hn _ _).mpr (k.trans (map_zero _).symm)).trans (map_zero _)

def Covariant (A : AV K) (M : Rect (d A) (d A)) : Prop :=
  ∀ n, 0 < n → ∀ σ : Gal K, ∃ c : Values.W → Values.W,
    ∀ x y, n • x = 0 → n • y = 0 →
      evaluate A M n (action A σ x) (action A σ y) = c (evaluate A M n x y)

def pairing (sk : Mᵀ = -M) (nz : M.det ≠ 0) (gal : Covariant A M) : Radical.Form A where
  e := evaluate A M
  skew n hn x y hx hy := by
    obtain ⟨u,rfl⟩ := Cross.onto hn hx
    obtain ⟨v,rfl⟩ := Cross.onto hn hy
    rw [value M hn,value M hn,IntegralForm.skew sk u v,frac_neg hn]
  add n hn x y z hx hy hz := by
    obtain ⟨u,rfl⟩ := Cross.onto hn hx
    obtain ⟨v,rfl⟩ := Cross.onto hn hy
    obtain ⟨w,rfl⟩ := Cross.onto hn hz
    rw [← map_add,value M hn,value M hn,value M hn,IntegralForm.add,frac_add hn]
  change _ _ hn hm _ _ := change M hm hn
  k := M.det.natAbs
  pos := Int.natAbs_pos.mpr nz
  bounded _ hn _ := bounded M hn
  gal := gal

#print axioms value
#print axioms change
#print axioms bounded
#print axioms pairing

theorem scaled {q : A.geometric.Hom B.geometric} {r : B.geometric.Hom A.geometric}
    {D : ℕ} (N : Rect (d B) (d B))
    (h : ∀ v w, form M v (Cross.act r w) = D • form N (Cross.act q v) w) :
    ∀ n, 0 < n → ∀ x y, n • x = 0 → n • y = 0 →
      evaluate A M n x (ev r y) = D • evaluate B N n (ev q x) y := by
  intro n hn x y hx hy
  obtain ⟨v,rfl⟩ := Cross.onto hn hx
  obtain ⟨w,rfl⟩ := Cross.onto hn hy
  rw [Cross.eval r hn,Cross.eval q hn,value M hn,value N hn,h,
    frac_eq hn,frac_eq hn,← map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast]

theorem paired {u v : A.geometric.EndRing}
    (h : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ x y : A.torsion p,
      evaluate A M p (ev u x.val) y.val = evaluate A M p x.val (ev v y.val)) :
    ∀ x y, form M (Cross.act u x) y = form M x (Cross.act v y) := by
  obtain ⟨N,hN⟩ := h
  intro x y
  apply sep N
  intro p hp gt
  have e := hN p hp gt ⟨Cross.point A p x,Cross.killed hp.pos x⟩
    ⟨Cross.point A p y,Cross.killed hp.pos y⟩
  change evaluate A M p (ev u (Cross.point A p x)) (Cross.point A p y) =
    evaluate A M p (Cross.point A p x) (ev v (Cross.point A p y)) at e
  rwa [Cross.eval u hp.pos,Cross.eval v hp.pos,value M hp.pos,value M hp.pos] at e

#print axioms scaled
#print axioms paired
end Coleman.PeriodForm
end
