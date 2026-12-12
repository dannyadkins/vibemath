import Mathlib.Topology.Covering.Basic
import frey_mazur.formal.Multiplier
import frey_mazur.formal.Duplication


set_option autoImplicit false
noncomputable section
namespace Coleman.LiftCoords
open Filter Topology Duplication Multiplier
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem global (f : E → W) (F : W → W) (d : Differentiable ℂ F)
    (eq : ∀ z, f (z+z) = F (f z)) (near : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ f z) :
    Differentiable ℂ f := by
  intro x
  obtain ⟨k,hk⟩ := ((Coleman.Dyadic.tendsto x).eventually near).exists
  induction k with
  | zero => simpa [Coleman.Dyadic.s] using hk
  | succ k ih =>
    apply ih
    have h : f = F ∘ f ∘ Coleman.Dyadic.s 1 := by
      funext z
      rw [Function.comp_apply,Function.comp_apply,← eq,Coleman.Dyadic.twice 0]
      simp [Coleman.Dyadic.s]
    have d' : DifferentiableAt ℂ f (Coleman.Dyadic.s 1 (Coleman.Dyadic.s k x)) := by
      simpa only [Coleman.Dyadic.s,smul_smul,← pow_add,Nat.add_comm 1 k] using hk
    rw [h]
    exact (d _).comp _ (d'.comp _ (Coleman.Dyadic.diff _ _))

theorem move [TopologicalSpace Y] (p : E →+ Y) (hp : IsCoveringMap p) (x : E) (hx : x ≠ 0) :
    ∃ t : ℂ, p (t • x) ≠ 0 := by
  obtain ⟨s,op,m,inj⟩ := hp.isLocalHomeomorph.isLocallyInjective 0
  have c : Continuous (fun t : ℂ => t • x) := by fun_prop
  have h : ∀ᶠ t : ℂ in 𝓝 0, t • x ∈ s :=
    c.continuousAt.eventually (op.mem_nhds (by simpa using m))
  obtain ⟨t,ht,nt⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).exists
  exact ⟨t,fun e => smul_ne_zero (show t ≠ 0 from nt) hx (inj ht m (e.trans (map_zero p).symm))⟩

structure Atlas (p : E →+ Y) (b : Y → Y → ℂ) where
  n : ℕ
  X : Y → Fin n → ℂ
  o : Fin n
  unit : X 0 o = 1
  separates : ∀ y, y ≠ 0 → ∃ i, X y i ≠ X 0 i * X y o
  localChart : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (X ∘ p) z
  F : (Fin n → ℂ) → (Fin n → ℂ)
  regular : Differentiable ℂ F
  double : ∀ c : ℂ, ∀ y : Y, F (c • X y) = (b y y * c^4) • X (y+y)

variable {p : E →+ Y} {b : Y → Y → ℂ}

def pull (p : E →+ Y) (b : Y → Y → ℂ) (z w : E) := b (p z) (p w)

theorem seed [TopologicalSpace Y] (hp : IsCoveringMap p) (A : Atlas p b)
    (D : System (pull p b)) (h0 : b 0 0 = 1) : Nonempty (Seed p b) := by
  let r := lift (pull p b)
  let θ := fun z => r z • A.X (p z)
  have zero : r 0 = 1 := Duplication.zero D (by rw [pull,map_zero,h0])
  have d : Differentiable ℂ θ := by
    apply global θ A.F A.regular
    · intro z
      have e := Duplication.law D z z
      change r (z+z) * r (z-z) = b (p z) (p z) * r z ^ 2 * r z ^ 2 at e
      rw [sub_self,zero,mul_one] at e
      unfold θ
      rw [A.double,map_add,e]
      congr 1
      ring
    · filter_upwards [Duplication.near D,A.localChart] with z hz k
      exact hz.smul k
  have c (i : Fin A.n) : Differentiable ℂ (fun z => r z * A.X (p z) i) :=
    (differentiable_pi.mp d) i
  refine ⟨⟨r,nonzero,Duplication.law D,⟨fun y => A.X y A.o,?_,c A.o⟩,?_⟩⟩
  · simp [A.unit]
  intro x hx
  obtain ⟨t,ht⟩ := move p hp x hx
  obtain ⟨i,hi⟩ := A.separates _ ht
  refine ⟨fun y => A.X y i - A.X 0 i * A.X y A.o,t,?_,by simp [A.unit],sub_ne_zero.mpr hi⟩
  simpa only [mul_sub,mul_left_comm (A.X 0 i)] using! (c i).sub ((c A.o).const_mul (A.X 0 i))

#print axioms global
#print axioms move
#print axioms seed
end Coleman.LiftCoords
end
