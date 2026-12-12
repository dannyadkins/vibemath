import frey_mazur.formal.Kummer
import frey_mazur.formal.Addition
import frey_mazur.formal.Cubical

set_option autoImplicit false
noncomputable section
namespace Coleman.Identities
open AV AV.Change AV.ExtensionPoints Kummer Addition
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Points.top
variable {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] [CharZero K] {A : AV K}
local notation "Ω" => AlgebraicClosure K

structure Data (A : AV K) where
  C : Coordinates A
  b : Values A ℂ → Values A ℂ → ℂ
  addition : Formula C.series b

namespace Data
variable (D : Data A)

set_option maxHeartbeats 600000 in
theorem natural (x y : A.Points) :
    ∃ t : Ω, D.b (includePt ℂ A x) (includePt ℂ A y) = algebraMap Ω ℂ t ∧
      ∀ σ : Gal K, D.b (includePt ℂ A (action A σ x)) (includePt ℂ A (action A σ y)) =
        algebraMap Ω ℂ (σ t) := by
  let m := includePt ℂ A
  let i := D.C.ν (m (x+y))
  let j := D.C.ν (m (x-y))
  obtain ⟨r,f,g,h⟩ := D.addition.prod i j
  have e (u v : A.Points) (hi : D.C.ν (m (u+v)) = i) (hj : D.C.ν (m (u-v)) = j) :
      D.b (m u) (m v) = ∑ k, D.C.W (m u) (f k) * D.C.W (m v) (g k) := by
    have a := h (m u) (m v)
    change D.b (m u) (m v) * D.C.X (m u+m v) i * D.C.X (m u-m v) j = _ at a
    rw [← map_add,← map_sub,← hi,← hj,D.C.unit,D.C.unit,mul_one,mul_one] at a
    exact a
  choose a ha ka using (fun k => D.C.field x (f k))
  choose c hc kc using (fun k => D.C.field y (g k))
  refine ⟨∑ k, a k * c k,?_,fun σ => ?_⟩
  · rw [e x y rfl rfl,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (congrArg₂ (· * ·) (ha k) (hc k)).trans (map_mul _ _ _).symm
  · rw [e _ _ (by rw [← map_add]; exact D.C.invariant _ σ)
         (by rw [← map_sub]; exact D.C.invariant _ σ),map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) (ka k σ) (kc k σ)

def β (x y : A.Points) := (D.natural x y).choose

theorem eq (x y : A.Points) :
    D.b (includePt ℂ A x) (includePt ℂ A y) = algebraMap Ω ℂ (D.β x y) :=
  (D.natural x y).choose_spec.1

def data : Cubical.Data A where
  β := D.β
  b := D.b
  nz x y := by
    intro h
    apply D.addition.nz (includePt ℂ A x) (includePt ℂ A y)
    rw [D.eq,h,map_zero]
  equiv σ x y := (algebraMap Ω ℂ).injective
    (((D.natural x y).choose_spec.2 σ).symm.trans (D.eq _ _))
  ext := D.eq
  analytic := by
    let _ := Points.compact (A := A) (F := ℂ)
    exact Frames.seed (Addition.bundle D.addition) (Universal.covering A) (Universal.onto A)

#print axioms natural
#print axioms data
end Data
open UniformBombieriLang.UniformPoints.PointBounds Module Model

def Inputs (g : ℕ) : Prop :=
  ∃ (m t N : ℕ) (T : Fin t → Set (Constants.Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (k : Type) [Field k] [NumberField k], ∃ (_ : Algebra (AlgebraicClosure k) ℂ)
      (D : ∀ A : AV k, Data A), Nonempty
        (Siegel.Charts (Criterion.hodge (Chow.graph k)
          (Automorphy.forms (fun A => Cubical.realize (D A).data)))
          (fun i => Constants.transfer (Constants.closure k) (T i)) g m)

theorem Inputs.cubical {g : ℕ} (h : Inputs g) : Cubical.Inputs g := by
  obtain ⟨m,t,N,T,hm,hyp,all⟩ := h
  refine ⟨m,t,N,T,hm,hyp,?_⟩
  intro k _ _
  obtain ⟨alg,D,charts⟩ := all k
  exact ⟨alg,fun A => (D A).data,charts⟩

theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (k : Type) [Field k] [NumberField k],
      finrank ℚ k ≤ deg → ∀ A : AV k, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Cubical.coleman input h.cubical deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (k : Type) [Field k] [NumberField k],
      finrank ℚ k ≤ deg → ∀ A B : AV k, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Cubical.tate input h.cubical deg

#print axioms Inputs.cubical
#print axioms coleman
#print axioms tate
end Coleman.Identities
end
