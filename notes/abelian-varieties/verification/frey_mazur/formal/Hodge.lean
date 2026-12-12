import frey_mazur.formal.Riemann
import frey_mazur.formal.PeriodForm

set_option autoImplicit false
noncomputable section
namespace Coleman.Hodge
open AV AV.Power AV.Change Model Period Coordinates Reduction IntegralForm
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ] {A B : AV K}

structure System (K : Type) [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ] where
  H : ∀ A : AV K, Riemann.Data (d A)
  linear : ∀ {A B : AV K} (f : A.geometric.Hom B.geometric) x,
    Cross.action f ((H A).J x) = (H B).J (Cross.action f x)
  algebraic : ∀ {A B : AV K} (F : RealSpace (d A) →ₗ[ℝ] RealSpace (d B)),
    (∀ z, ∃ w, vec w = F (vec z)) → (∀ x, F ((H A).J x) = (H B).J (F x)) →
    ∃ f : A.geometric.Hom B.geometric, Cross.action f = F
  gal : ∀ n : ℕ, 0 < n → ∀ σ : Gal K, ∃ c : Values.W → Values.W,
    ∀ (A : AV K) (x y : A.Points), n • x = 0 → n • y = 0 →
      PeriodForm.evaluate A (H A).M n (action A σ x) (action A σ y) =
        c (PeriodForm.evaluate A (H A).M n x y)

namespace System
variable (S : System K)

def start (A : AV K) : Radical.Form A :=
  PeriodForm.pairing (S.H A).M (S.H A).skew (S.H A).det (by
    intro n hn σ
    obtain ⟨c,h⟩ := S.gal n hn σ
    exact ⟨c,h A⟩)

theorem adjoint (q : A.geometric.Hom B.geometric) :
    ∃ (r : B.geometric.Hom A.geometric) (D : ℕ), 0 < D ∧
      ∀ x y, form (S.H A).M x (Cross.act r y) = D • form (S.H B).M (Cross.act q x) y := by
  let Q := LinearMap.toMatrix' (Cross.act q).toIntLinearMap
  let M := (S.H A).M
  let N := (S.H B).M
  let C := Riemann.adj M N Q
  let D := M.det.natAbs ^ 2
  have e (x y) : form M x (C *ᵥ y) = D • form N (Cross.act q x) y := by
    have eq : Q *ᵥ x = Cross.act q x := LinearMap.toMatrix'_mulVec _ _
    rw [← eq]
    exact Riemann.adj_eq M N Q x y
  have a := Riemann.extend M N (Cross.action q) (Riemann.lift C) D (by
    intro x y
    rw [Riemann.lift_eq,← Cross.act_eq,Riemann.real_vec,Riemann.real_vec,e,
      nsmul_eq_mul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast])
  obtain ⟨r,hr⟩ := S.algebraic (A := B) (B := A) (Riemann.lift C)
    (fun z => ⟨_,(Riemann.lift_eq C z).symm⟩)
    ((S.H A).commute (S.H B) _ _ D a (S.linear q))
  refine ⟨r,D,pow_pos (Int.natAbs_pos.mpr (S.H A).det) _,?_⟩
  intro x y
  have eq : Cross.act r y = C *ᵥ y := Torus.vec_inj (by
    rw [Cross.act_eq,hr,Riemann.lift_eq])
  rw [eq]
  exact e x y

#print axioms start
#print axioms adjoint

theorem positive (u v : A.geometric.EndRing)
    (e : ∀ x y, form (S.H A).M (Cross.act u x) y = form (S.H A).M x (Cross.act v y))
    (hu : u ≠ 0) : 0 < traceT (Cross.T A).t (u*v) := by
  let M := (S.H A).M
  have adj := Riemann.extend M M (Cross.action u) (Cross.action v) 1 (by
    intro x y
    rw [one_smul,← Cross.act_eq,← Cross.act_eq,Riemann.real_vec,Riemann.real_vec]
    exact congrArg (fun z : ℤ => (z : ℝ)) (e x y).symm)
  obtain ⟨P,hP⟩ := (S.H A).frame
  have eq : realAction P (Cross.T A).t v = (realAction P (Cross.T A).t u)ᵀ := by
    apply Analytic.transpose_of_dot
    intro a b
    obtain ⟨x,rfl⟩ := P.surjective a
    obtain ⟨y,rfl⟩ := P.surjective b
    rw [Analytic.equivariant,Analytic.equivariant,hP,hP,← Cross.same,← Cross.same,
      ← S.linear v,adj,one_smul]
  have inj := real_inj P ((Cross.T A).faithful (geo_inj A))
  have nz : realAction P (Cross.T A).t u ≠ 0 := fun z => hu (inj (z.trans (map_zero _).symm))
  have h : (0 : ℝ) < ↑(traceT (Cross.T A).t (u*v)) := by
    rw [← real_trace P,map_mul,eq,Metric.hs_formula]
    exact Metric.hs_pos nz
  exact_mod_cast h

theorem trace (A : AV K) :
    ∃ T : A.geometric.EndRing →+ ℤ, ∀ u v : A.geometric.EndRing,
      (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ x y : A.torsion p,
        (S.start A).e p (ev u x.val) y.val = (S.start A).e p x.val (ev v y.val)) →
      u ≠ 0 → 0 < T (u*v) := by
  refine ⟨traceT (Cross.T A).t,?_⟩
  intro u v h
  exact S.positive u v (PeriodForm.paired (S.H A).M (u := u) (v := v) h)

#print axioms positive
#print axioms trace
end System
end Coleman.Hodge
end
