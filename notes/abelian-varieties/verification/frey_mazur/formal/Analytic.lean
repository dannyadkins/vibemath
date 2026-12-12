import frey_mazur.formal.Periods
import frey_mazur.formal.Fiber
import frey_mazur.formal.Covering
import frey_mazur.formal.Logarithm
import frey_mazur.formal.Forms

set_option autoImplicit false
noncomputable section
namespace Coleman.Analytic
open AV AV.Change AV.ExtensionPoints AV.Power Model Period Coordinates Module Torus Matrix
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] {A : AV K}
    {L : Type} [Field L] [Algebra (AlgebraicClosure K) L]

abbrev TorusData (A : AV K) (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] :=
  Uniform (d A) (geoRep A) (Values A L)

/-- A compact connected topology and local additive coordinates on extension points.
All geometric endomorphisms are required to act continuously. -/
structure Atlas (A : AV K) (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] where
  top : TopologicalSpace (Values A L)
  group : @IsTopologicalAddGroup (Values A L) top _
  compact : @CompactSpace (Values A L) top
  conn : @PreconnectedSpace (Values A L) top
  localExp : @Logarithm.Chart (d A) (Values A L) _ top
  cont : ∀ u, @Continuous _ _ top top (repL L A u)

theorem uniform (C : Atlas A L) : ∃ U : TorusData A L,
    @IsCoveringMap _ _ _ C.top U.exp ∧ U.map = (fun u => applyEnd L u) := by
  let := C.top
  let := C.group
  let := C.compact
  let := C.conn
  obtain ⟨q,hq,sur,h⟩ := Covering.normalized C.localExp.exp C.localExp.cover C.localExp.onto
  obtain ⟨F,hF⟩ := Covering.linear_action q hq (repL L A) C.cont
  exact ⟨⟨q,sur,h,includePt L A,ExtensionPoints.inj L A,ExtensionPoints.torsion L A,F,
    fun u => applyEnd L u,hF,ExtensionPoints.natural L⟩,hq,rfl⟩

def betti (U : TorusData A L) : Betti A :=
  ⟨U.t,U.faithful (geo_inj A),U.comparison⟩

omit [CharZero K] in
theorem equivariant (U : TorusData A L) (P : Coord (d A)) (u : A.geometric.EndRing)
    (x : RealSpace (d A)) : Matrix.toLin' (realAction P U.t u) (P x) = P (U.F u x) := by
  let a := (Matrix.toLin' (realAction P U.t u)).comp P.toLinearMap
  let b := P.toLinearMap.comp (U.F u)
  have e : a = b := Torus.eq_on_vec fun z => by
    change Matrix.toLin' (realAction P U.t u) (P (vec z)) = P (U.F u (vec z))
    rw [intertwines P U.t,U.t_eq]
  exact DFunLike.congr_fun e x

theorem transpose_of_dot {n : ℕ} (f g : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x y : RealSpace n, (Matrix.toLin' f x) ⬝ᵥ y = x ⬝ᵥ Matrix.toLin' g y) : g = fᵀ := by
  ext i j
  have e := h (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simpa [Matrix.toLin'_apply] using e.symm

#print axioms uniform
#print axioms betti
#print axioms equivariant
#print axioms transpose_of_dot

variable {D : Adjoint K} {a : D.Pol A} {C : Betti A} {P : Coord (d A)}

structure Rosati (a : D.Pol A) (C : Betti A) (P : Coord (d A)) : Prop where
  exists_adj : ∀ x, ∃ y, D.rel a a x y
  gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
    D.rel a a ((extension A).gal g x) ((extension A).gal g y)
  ros : ∀ x y, D.rel a a x y → realAction P C.t y = (realAction P C.t x)ᵀ

namespace Rosati
variable (R : Rosati a C P)

include R in
theorem iff_adj (x y : A.geometric.EndRing) :
    D.rel a a x y ↔ realAction P C.t y = (realAction P C.t x)ᵀ := by
  refine ⟨R.ros x y,fun e => ?_⟩
  obtain ⟨z,hz⟩ := R.exists_adj x
  exact (real_inj P C.faithful (e.trans (R.ros x z hz).symm)).symm ▸ hz

include R in
theorem ground_adj (u : A.EndRing) : ∃ v : A.EndRing,
    D.rel a a ((extension A).inclusion u) ((extension A).inclusion v) := by
  obtain ⟨y,hy⟩ := R.exists_adj ((extension A).inclusion u)
  have fix (g : Gal K) : (extension A).gal g ((extension A).inclusion u) =
      (extension A).inclusion u := ((extension A).fixed _).mpr ⟨u,rfl⟩ g
  have fixed (g : Gal K) : (extension A).gal g y = y := by
    have e := R.gal g _ _ hy
    rw [fix g] at e
    exact real_inj P C.faithful ((R.ros _ _ e).trans (R.ros _ _ hy).symm)
  obtain ⟨v,hv⟩ := ((extension A).fixed _).mp fixed
  exact ⟨v,by rw [hv];exact hy⟩

def adj (u : A.EndRing) : A.EndRing := (R.ground_adj u).choose

theorem eq (u : A.EndRing) :
    realAction P C.matrix (R.adj u) = (realAction P C.matrix u)ᵀ :=
  R.ros _ _ (R.ground_adj u).choose_spec

def dag : A.EndRing →+ A.EndRing where
  toFun := R.adj
  map_zero' := real_inj P C.faithful_matrix (by rw [R.eq,map_zero,transpose_zero])
  map_add' u v := real_inj P C.faithful_matrix (by
    rw [R.eq,map_add,map_add,R.eq,R.eq,transpose_add])

def polar : Model.Polar A where
  toBetti := C
  P := P
  dag := R.dag
  adj := R.eq
  invariant g u v e := R.ros _ _ (R.gal g u v ((R.iff_adj u v).mpr e))

#print axioms iff_adj
#print axioms ground_adj
#print axioms polar
end Rosati

/-- The action of a pair of geometric adjoints on the real covering space
is adjoint for a single positive inner product, given in orthonormal coordinates. -/
def Compatible (a : D.Pol A) (C : Atlas A L) : Prop :=
  ∀ q : RealSpace (d A) →+ Values A L, @IsCoveringMap _ _ _ C.top q →
    Function.Surjective q → ∃ P : Coord (d A),
    ∀ u v, D.rel a a u v → ∀ f g : Module.End ℝ (RealSpace (d A)),
    (∀ x, q (f x) = applyEnd L u (q x)) → (∀ x, q (g x) = applyEnd L v (q x)) →
    ∀ x y, P (f x) ⬝ᵥ P y = P x ⬝ᵥ P (g y)

theorem realize (T : Atlas A L) (c : Compatible a T)
    (adj : ∀ x, ∃ y, D.rel a a x y)
    (gal : ∀ g : Gal K, ∀ x y, D.rel a a x y →
      D.rel a a ((extension A).gal g x) ((extension A).gal g y)) :
    ∃ (B : Betti A) (P : Coord (d A)), Rosati a B P := by
  obtain ⟨U,hU,hu⟩ := uniform T
  obtain ⟨Q,hQ⟩ := c U.exp hU U.onto
  refine ⟨betti U,Q,adj,gal,?_⟩
  intro u v e
  have eq (w : A.geometric.EndRing) (x) :
      U.exp (U.F w x) = applyEnd L w (U.exp x) := by rw [U.exp_F,hu]
  apply transpose_of_dot
  intro x y
  obtain ⟨x,rfl⟩ := Q.surjective x
  obtain ⟨y,rfl⟩ := Q.surjective y
  change Matrix.toLin' (realAction Q U.t u) (Q x) ⬝ᵥ Q y =
    Q x ⬝ᵥ Matrix.toLin' (realAction Q U.t v) (Q y)
  rw [equivariant,equivariant]
  exact hQ u v e _ _ (eq u) (eq v) x y

#print axioms realize
end Coleman.Analytic
end
