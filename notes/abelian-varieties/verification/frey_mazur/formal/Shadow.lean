import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Shadow
open Filter Topology
variable {I : Type} (U : Ultrafilter I) (F : Type) [NormedField F] [ProperSpace F]

abbrev Ultra := Germ (U : Filter I) F

def germ : (I → F) →+* Ultra U F := Germ.coeRingHom _

variable {F}

theorem small (f : I → F) (h : ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ 1) :
    ∃ a : F, (germ U F f).Tendsto (𝓝 a) := by
  have b : Metric.closedBall (0 : F) 1 ∈ U.map f := by
    change ∀ᶠ i in (U : Filter I), f i ∈ Metric.closedBall (0 : F) 1
    simpa [Metric.mem_closedBall] using h
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0 : F) 1).ultrafilter_le_nhds' _ b
  exact ⟨a,Germ.coe_tendsto.mpr ha⟩

omit [ProperSpace F] in
theorem sum {x y : Ultra U F} {a b : F} (hx : x.Tendsto (𝓝 a)) (hy : y.Tendsto (𝓝 b)) :
    (x+y).Tendsto (𝓝 (a+b)) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).add (Germ.coe_tendsto.mp hy))

omit [ProperSpace F] in
theorem product {x y : Ultra U F} {a b : F} (hx : x.Tendsto (𝓝 a)) (hy : y.Tendsto (𝓝 b)) :
    (x*y).Tendsto (𝓝 (a*b)) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g => exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).mul (Germ.coe_tendsto.mp hy))

omit [ProperSpace F] in
theorem neg {x : Ultra U F} {a : F} (hx : x.Tendsto (𝓝 a)) :
    (-x).Tendsto (𝓝 (-a)) := by
  induction x using Germ.inductionOn with
  | _ f => exact Germ.coe_tendsto.mpr (Germ.coe_tendsto.mp hx).neg

omit [ProperSpace F] in
theorem unique {x : Ultra U F} {a b : F} (hx : x.Tendsto (𝓝 a)) (hy : x.Tendsto (𝓝 b)) :
    a = b := by
  induction x using Germ.inductionOn with
  | _ f => exact tendsto_nhds_unique (Germ.coe_tendsto.mp hx) (Germ.coe_tendsto.mp hy)

variable (F)

/-- The convergent germs in the ultrapower of a proper normed field. -/
def ring : ValuationSubring (Ultra U F) where
  carrier := {x | ∃ a, x.Tendsto (𝓝 a)}
  zero_mem' := ⟨0,Germ.coe_tendsto.mpr tendsto_const_nhds⟩
  one_mem' := ⟨1,Germ.coe_tendsto.mpr tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,sum U ha hb⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,product U ha hb⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨_,neg U ha⟩
  mem_or_inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      rcases U.em (fun i => ‖f i‖ ≤ 1) with h | h
      · exact Or.inl (small U f h)
      · right
        apply small U (fun i => (f i)⁻¹)
        filter_upwards [h] with i hi
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hi)

def diagonal : F →+* ring U F where
  toFun a := ⟨germ U F (fun _ => a),a,Germ.coe_tendsto.mpr tendsto_const_nhds⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def st (x : ring U F) : F := Classical.choose x.property

theorem converges (x : ring U F) : x.val.Tendsto (𝓝 (st U F x)) :=
  Classical.choose_spec x.property

def standard : ring U F →+* F where
  toFun := st U F
  map_one' := unique U (converges U F _) (Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_zero' := unique U (converges U F _) (Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_add' x y := unique U (converges U F _) (sum U (converges U F x) (converges U F y))
  map_mul' x y := unique U (converges U F _) (product U (converges U F x) (converges U F y))

theorem retraction : (standard U F).comp (diagonal U F) = RingHom.id F :=
  RingHom.ext fun x => unique U (converges U F (diagonal U F x)) (Germ.coe_tendsto.mpr tendsto_const_nhds)

theorem limit (x : ring U F) (f : I → F) (h : germ U F f = x.val) :
    Tendsto f (U : Filter I) (𝓝 (standard U F x)) :=
  Germ.coe_tendsto.mp (show (germ U F f).Tendsto (𝓝 (st U F x)) by rw [h];exact converges U F x)

#print axioms ring
#print axioms retraction
#print axioms limit
end Coleman.Shadow
end
