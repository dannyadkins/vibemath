import frey_mazur.formal.Origin
import frey_mazur.formal.Rosati

set_option autoImplicit false
noncomputable section
namespace Coleman.Positive
open AV AV.Change AV.ExtensionPoints AV.Power Model Period Module
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A : AV K} {D : Adjoint K} {a : D.Pol A}

/-- Algebraic positivity. No choice of a basis, coordinates on a tangent space,
periods, Betti representation or covering space occurs here. -/
structure Trace (a : D.Pol A) where
  T : A.geometric.EndRing →+ ℤ
  dag : A.geometric.EndRing →+ A.geometric.EndRing
  iff_dag : ∀ x y, D.rel a a x y ↔ dag x = y
  pos : ∀ x, x ≠ 0 → 0 < T (x * dag x)

namespace Trace
variable (H : Trace a)
local notation "R" => A.geometric.EndRing

theorem inv (x : R) : H.dag (H.dag x) = x :=
  (H.iff_dag _ _).mp (D.symm ((H.iff_dag _ _).mpr rfl))

theorem mul (x y : R) : H.dag (x*y) = H.dag y * H.dag x :=
  (H.iff_dag _ _).mp (D.compose ((H.iff_dag x _).mpr rfl) ((H.iff_dag y _).mpr rfl))

def form : Rosati.Form R where
  B := {
    toFun x := {
      toFun := fun y => H.T (x * H.dag y) + H.T (y * H.dag x)
      map_zero' := by simp
      map_add' := by intro y z; rw [map_add,mul_add,add_mul,map_add,map_add];abel }
    map_zero' := by ext y;simp
    map_add' := by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change H.T ((x+y)*H.dag z) + H.T (z*H.dag (x+y)) =
        (H.T (x*H.dag z) + H.T (z*H.dag x)) + (H.T (y*H.dag z) + H.T (z*H.dag y))
      rw [map_add H.dag,mul_add,add_mul,map_add,map_add]
      abel }
  symm x y := add_comm _ _
  pos x hx := add_pos (H.pos x hx) (H.pos x hx)

theorem adjoint {u v : R} (e : D.rel a a u v) (x y : R) :
    H.form.B (x*u) y = H.form.B x (y*v) := by
  change H.T ((x*u)*H.dag y) + H.T (y*H.dag (x*u)) =
    H.T (x*H.dag (y*v)) + H.T ((y*v)*H.dag x)
  rw [H.mul,H.mul,(H.iff_dag _ _).mp e,(H.iff_dag _ _).mp (D.symm e),mul_assoc,mul_assoc]

#print axioms adjoint

variable [NumberField K] [Algebra (AlgebraicClosure K) ℂ]

include H in
theorem compatible (C : Analytic.Atlas A ℂ) : Analytic.Compatible a C := by
  let := C.top
  let := C.group
  intro q hq _
  obtain ⟨F,hF⟩ := Covering.linear_action q hq (repL ℂ A) C.cont
  obtain ⟨r,_,⟨b⟩⟩ := Uniformization.rank K A
  obtain ⟨P,hP⟩ := Rosati.realize b H.form F
  refine ⟨P,fun u v e f g hf hg x y => ?_⟩
  have eq (z : R) (w : Module.End ℝ (RealSpace (d A)))
      (h : ∀ t, q (w t) = applyEnd ℂ z (q t)) : w = F z :=
    LinearMap.ext (Tangent.unique hq _ _ (fun t => (h t).trans (hF z t).symm))
  rw [eq u f hf,eq v g hg]
  exact hP u v (H.adjoint e) x y

#print axioms compatible
end Trace

variable [NumberField K]

structure Principal (D : Adjoint K) (A : AV K) (m : ℕ) where
  a : D.Pol A
  prod : D.Pol (X A)
  axes : ∀ i, D.rel a prod (geometric_map (inc A i)) (geometric_map (pr A i))
  positive : Trace a
  gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
    D.rel a a ((extension A).gal g x) ((extension A).gal g y)
  weil : ∀ p : ℕ, ∀ [Fact p.Prime], m < p → Nonempty (Pairing.Weil a prod p)

def Principal.pairing {m : ℕ} (B : Principal D A m) : Pairing.Principal D A m := by
  let _ := Uniformization.embedding K
  let Z := Smooth.atlas (Uniformization.manifold A)
  exact ⟨B.a,B.prod,B.axes,fun x => ⟨_,(B.positive.iff_dag x _).mpr rfl⟩,
    B.gal,⟨ℂ,inferInstance,inferInstance,Z,B.positive.compatible Z⟩,B.weil⟩

#print axioms Principal.pairing

open AV.Power.Zarhin Tables Constants UniformBombieriLang.UniformPoints.PointBounds
def Inputs (g : ℕ) : Prop :=
  ∃ (m b N : ℕ) (T : Fin b → Set (Poly (AlgebraicClosure ℚ) N)),
    2 < m ∧ (∀ i, Forms.Hyperbolic (T i)) ∧
    ∀ (K : Type) [Field K] [NumberField K], ∃ (D : Adjoint K),
      (∀ n, n ≤ (m ^ (16*g))^4 →
        Nonempty (Selected D (fun i => Constants.transfer (Constants.closure K) (T i)) g m n)) ∧
      (∀ A : AV K, Nonempty (Polarizable D A)) ∧
      (∀ Z : AV K, Nonempty (D.Pol Z) → Nonempty (Principal D Z m))

theorem Inputs.charts {g : ℕ} (h : Inputs g) : Charts.Inputs g := by
  obtain ⟨m,b,N,T,hm,hyp,all⟩ := h
  refine ⟨m,b,N,T,hm,hyp,?_⟩
  intro K _ _
  obtain ⟨D,sel,pol,pp⟩ := all K
  exact ⟨D,sel,pol,fun Z hZ => ⟨(pp Z hZ).some.pairing⟩⟩

#print axioms Inputs.charts
theorem coleman {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs g) (deg : ℕ) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A : AV K, A.dim ≤ g →
        represented t A.EndRing ∧ represented t A.geometric.EndRing :=
  Charts.coleman input h.charts deg

theorem tate {g : ℕ} (input : Coleman.Charts.FixedCount) (h : Inputs (3*g)) (deg : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ deg → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Charts.tate input h.charts deg

#print axioms coleman
#print axioms tate
end Coleman.Positive
end
