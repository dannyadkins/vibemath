import frey_mazur.formal.KernelMatrix
import frey_mazur.formal.Theta
import frey_mazur.formal.Exponent
import frey_mazur.formal.Criterion

set_option autoImplicit false
noncomputable section
namespace Coleman.Automorphy
open AV AV.Change AV.ExtensionPoints Model Period Differentiation KernelMatrix
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
attribute [local instance] Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K}
local notation "Ω" => AlgebraicClosure K

structure Data (A : AV K) where
  β : A.Points → A.Points → Ω
  nz : ∀ u v, β u v ≠ 0
  equiv : ∀ σ : Gal K, ∀ u v, σ (β u v) = β (action A σ u) (action A σ v)
  lift : Theta.Lift (Universal.cover A) (includePt ℂ A) β

namespace Data
variable (D : Data A)

def lat (A : AV K) (x : Λ (d A)) := L A (vec x)

theorem period (x : Λ (d A)) : D.lift.H.Twist D.lift.r (lat A x) := by
  apply D.lift.twist
  rw [lat,Universal.evaluate,(Cross.T A).period]
  exact ⟨_,rfl⟩

theorem integral (x y : Λ (d A)) :
    ∃ m : ℤ, D.lift.H.alt (lat A x) (lat A y) = (m : ℝ) :=
  D.lift.H.integral D.lift.r D.lift.nz (D.period x) (D.period y)

def M := table D.lift.H (L A).toLinearEquiv D.integral

theorem skew : D.Mᵀ = - D.M := KernelMatrix.skew _ _ _

theorem metric (x y) : Riemann.real D.M x (J A y) = (D.lift.H.B (L A x) (L A y)).re := by
  erw [M,KernelMatrix.eval]
  change D.lift.H.alt (L A x) (L A (J A y)) = _
  rw [apply_J,D.lift.H.metric]

theorem symm (x y) : Riemann.real D.M x (J A y) = Riemann.real D.M y (J A x) := by
  rw [D.metric,D.metric,D.lift.H.symm (L A x),Complex.conj_re]

theorem pos (x) (hx : x ≠ 0) : 0 < Riemann.real D.M x (J A x) := by
  rw [D.metric]
  let _ := Points.compact (A := A) (F := ℂ)
  have hp : IsOpenQuotientMap (Universal.cover A) :=
    ⟨Universal.onto A,(Universal.covering A).continuous,(Universal.covering A).isOpenMap⟩
  exact D.lift.positive hp (KernelMatrix.continuous _) _ ((map_ne_zero_iff _ (L A).injective).mpr hx)

theorem fraction {n : ℕ} (hn : 0 < n) (x : Λ (d A)) :
    Universal.cover A ((n : ℝ)⁻¹ • lat A x) = includePt ℂ A (Cross.point A n x) := by
  rw [lat,← map_smul,Universal.evaluate,Cross.formula hn]

theorem equation {n : ℕ} (hn : 0 < n) (x y : A.Points) (hx : n • x = 0) (hy : n • y = 0) :
    Exponent.value (PeriodForm.evaluate A D.M n x y) = algebraMap Ω ℂ (Cube.term D.β x y n) := by
  obtain ⟨x,rfl⟩ := Cross.onto hn hx
  obtain ⟨y,rfl⟩ := Cross.onto hn hy
  rw [← D.lift.compare (fraction hn x) (fraction hn y) D.nz,
    D.lift.H.commutator D.lift.r D.lift.nz hn (D.period x) (D.period y),
    PeriodForm.value _ hn,IntegralForm.frac,Exponent.exp,M]
  erw [KernelMatrix.lattice]
  rfl

#print axioms integral
#print axioms pos
#print axioms equation
end Data

section
variable {k : Type} [Field k] [NumberField k] [Algebra (AlgebraicClosure k) ℂ]

def forms (D : ∀ A : AV k, Data A) : Criterion.Forms k where
  M A := (D A).M
  skew A := (D A).skew
  symm A := (D A).symm
  pos A := (D A).pos
  gal n hn σ := by
    let τ : AlgebraicClosure k →+* AlgebraicClosure k := σ.toRingEquiv.toRingHom
    refine ⟨Exponent.transport τ,?_⟩
    intro A x y hx hy
    apply Exponent.action τ ((D A).equation hn x y hx hy)
    rw [(D A).equation hn _ _ (by rw [← map_nsmul,hx,map_zero]) (by rw [← map_nsmul,hy,map_zero])]
    rw [Cube.natural (β := (D A).β) (γ := (D A).β) τ (action A σ) ((D A).equiv σ)]

#print axioms forms
end
end Coleman.Automorphy
end
