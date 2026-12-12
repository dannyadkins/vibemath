import frey_mazur.formal.Action
import frey_mazur.formal.Structure
import frey_mazur.formal.Branch

set_option autoImplicit false
noncomputable section
namespace Coleman.Origin
open CategoryTheory AlgebraicGeometry AV AV.ExtensionPoints AV.Change Action Topology Filter Period
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K} {n : ℕ}
local notation "Ω" => AlgebraicClosure K
local notation "Y" => Values A ℂ
local notation "E" => Fin n → ℂ

abbrev Patch (A : AV K) (n : ℕ) :=
  Structure.Patch A.geometric (up (AlgebraicClosure K) (0 : A.Points)).left n

variable (C : Patch A n)

abbrev carrier : CommRingCat.{0} := C.R
abbrev inclusion : Spec (carrier C) ⟶ A.geometric.G.X.left := C.v
local instance : Algebra Ω (carrier C) := C.alg
local instance : Algebra (MvPolynomial (Fin n) Ω) (carrier C) := C.poly
local instance : IsScalarTower Ω (MvPolynomial (Fin n) Ω) (carrier C) := C.tower
local instance : Algebra.IsStandardEtale (MvPolynomial (Fin n) Ω) (carrier C) := C.std
local instance : IsOpenImmersion (inclusion C) := C.op

omit [Algebra Ω ℂ] in
theorem base : inclusion C ≫ A.geometric.G.X.hom =
    Spec.map (CommRingCat.ofHom (algebraMap Ω (carrier C))) := C.base
omit [Algebra Ω ℂ] in
theorem lifts : C.y ≫ inclusion C = (up Ω (0 : A.Points)).left := C.lifts

def point (a : (carrier C) →ₐ[Ω] ℂ) : Strong.Points ℂ (Spec (carrier C)) :=
  Spec.map (CommRingCat.ofHom a.toRingHom)

def send (a : (carrier C) →ₐ[Ω] ℂ) : Y :=
  Additive.ofMul (Over.homMk (point C a ≫ (inclusion C)) (by
    rw [Category.assoc,base C,point,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))))

theorem decode (p : Strong.Points ℂ (Spec (carrier C))) (y : Y)
    (h : p ≫ (inclusion C) = Points.forget A ℂ y) : ∃ a : (carrier C) →ₐ[Ω] ℂ, send C a = y := by
  obtain ⟨r,rfl⟩ := Spec.map_surjective p
  have e : (Spec.map r ≫ (inclusion C)) ≫ A.geometric.G.X.hom = (domain K ℂ).hom := by
    rw [h]
    exact Over.w _
  rw [Category.assoc,base C,← Spec.map_comp] at e
  change _ = Spec.map (CommRingCat.ofHom (algebraMap Ω ℂ)) at e
  have k := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let a : (carrier C) →ₐ[Ω] ℂ := { r.hom with commutes' := DFunLike.congr_fun k }
  exact ⟨a,Points.faithful.injective h⟩

theorem contains : ∃ a : (carrier C) →ₐ[Ω] ℂ, send C a = 0 := by
  apply decode C (j Ω ℂ ≫ C.y)
  rw [Category.assoc,lifts C]
  have e := congrArg (Points.forget A ℂ) (map_zero (includePt ℂ A))
  exact e

theorem open_range : IsOpen (Set.range (send C)) := by
  have e : Set.range (send C) = Points.forget A ℂ ⁻¹' Set.range (Strong.push ℂ (inclusion C)) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨point C a,rfl⟩
    rintro ⟨p,h⟩
    exact decode C p y h
  rw [e]
  exact (Strong.embedding (inclusion C)).isOpen_range.preimage Points.faithful.continuous

theorem point_inj : Function.Injective (point C) := by
  intro a b h
  unfold point at h
  have e := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  apply AlgHom.ext
  intro x
  have ev := DFunLike.congr_fun e x
  exact ev

theorem send_inj : Function.Injective (send C) :=
  fun _ _ e => point_inj C ((cancel_mono (inclusion C)).mp (congrArg (Points.forget A ℂ) e))

theorem read (r : (carrier C)) (a : (carrier C) →ₐ[Ω] ℂ) : Strong.value ℂ r (point C a) = a r := by
  rw [Strong.value,point,Spec.preimage_map]
  rfl

theorem continuity {S : Type} [TopologicalSpace S] {x : S} {a : S → ((carrier C) →ₐ[Ω] ℂ)}
    (h : ∀ r, ContinuousAt (fun t => a t r) x) : ContinuousAt (fun t => send C (a t)) x := by
  have e : ContinuousAt (fun t => point C (a t)) x := by
    apply Strong.limit_affine
    intro r
    simp only [Function.comp_def,read]
    exact h r
  exact Points.faithful.isInducing.continuousAt_iff.mpr
    ((Strong.morphism (inclusion C)).continuousAt.comp e)

#print axioms contains
#print axioms open_range
#print axioms send_inj
#print axioms continuity

def back : Y → ((carrier C) →ₐ[Ω] ℂ) :=
  let _ : Nonempty ((carrier C) →ₐ[Ω] ℂ) := ⟨(contains C).choose⟩
  Function.invFun (send C)

theorem back_send (a : (carrier C) →ₐ[Ω] ℂ) : back C (send C a) = a :=
  let _ : Nonempty ((carrier C) →ₐ[Ω] ℂ) := ⟨a⟩
  Function.leftInverse_invFun (send_inj C) a

theorem back_cont {y : Y} (h : y ∈ Set.range (send C)) (r : (carrier C)) :
    ContinuousAt (fun z => back C z r) y := by
  have ca : ContinuousAt (fun z => point C (back C z)) y := by
    apply (Strong.embedding (F := ℂ) (inclusion C)).isEmbedding.isInducing.continuousAt_iff.mpr
    apply Points.faithful.continuous.continuousAt.congr
    filter_upwards [(open_range C).mem_nhds h] with z hz
    obtain ⟨a,rfl⟩ := hz
    simp only [Function.comp_apply,back_send]
    rfl
  simpa only [Function.comp_def,read] using (Strong.coordinate r).continuousAt.comp ca

theorem vars_cont {y : Y} (h : y ∈ Set.range (send C)) :
    ContinuousAt (fun z => Branch.vars n (back C z)) y :=
  continuousAt_pi.mpr fun _ => back_cont C h _

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : F}

theorem chart_plot (a : F → ((carrier C) →ₐ[Ω] ℂ)) (h : ∀ r, ContDiffAt ℝ 2 (fun t => a t r) x) :
    Plot x (fun t => send C (a t)) := by
  obtain ⟨b,e⟩ := Jet.assemble (R := (carrier C)) a h
  refine ⟨b ≫ (inclusion C),fun t => ?_⟩
  rw [Jet.family,← Category.assoc,← Jet.family,e]
  rfl

theorem back_regular {p : F → Y} (hz : p x = 0) (hp : Plot x p) (r : (carrier C)) :
    ContDiffAt ℝ 2 (fun t => back C (p t) r) x := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨z,hz'⟩ := contains C
  have e : point C z ≫ (inclusion C) = Jet.family a x := by
    rw [ha,hz,← hz']
    rfl
  obtain ⟨b,hb⟩ := Jet.coordinates (inclusion C) a _ e
  apply (Jet.regular b r).congr_of_eventuallyEq
  filter_upwards [hb] with t ht
  have l := ht.trans (ha t)
  obtain ⟨w,hw⟩ := decode C _ _ l
  have h : Jet.family b t = point C w := (cancel_mono (inclusion C)).mp
    (l.trans (congrArg (Points.forget A ℂ) hw.symm))
  rw [h,read,← hw,back_send]

theorem vars_regular {p : F → Y} (hz : p x = 0) (hp : Plot x p) :
    ContDiffAt ℝ 2 (fun t => Branch.vars n (back C (p t))) x :=
  contDiffAt_pi.mpr fun _ => back_regular C hz hp _
end

#print axioms vars_cont
#print axioms chart_plot
#print axioms vars_regular

def complexSpace (n : ℕ) : RealSpace (2*n) ≃L[ℝ] (Fin n → ℂ) :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simp [RealSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm])).toContinuousLinearEquiv

#print axioms complexSpace

include C in
theorem build : Nonempty (Action.Germ A (2*n)) := by
  let P : StandardEtalePresentation (MvPolynomial (Fin n) Ω) (carrier C) :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  obtain ⟨a,za⟩ := contains C
  obtain ⟨f,hf,localF,loc⟩ := Branch.parameterize P a
  let v := Branch.vars n a
  let L := complexSpace n
  let g := fun x : RealSpace (2*n) => v + L x
  let r := fun y : (E) => L.symm (y - v)
  have gd : ContDiff ℝ 2 g := contDiff_const.add L.contDiff
  have rd : ContDiff ℝ 2 r := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have gz : g 0 = v := by simp [g]
  have gl (x) : r (g x) = x := by simp [g,r]
  have gr (x) : g (r x) = x := by simp [g,r]
  let α := fun x => send C (f (g x))
  let β := fun y => r (Branch.vars n (back C y))
  have zero : α 0 = 0 := by
    dsimp [α]
    rw [gz,show v = Branch.vars n a from rfl,hf,za]
  have left : ∀ᶠ x in 𝓝 (0 : RealSpace (2*n)), ContinuousAt α x ∧ β (α x) = x := by
    have t : Tendsto g (𝓝 0) (𝓝 v) := gz ▸ gd.continuous.tendsto 0
    filter_upwards [t.eventually localF] with x h
    refine ⟨continuity C (a := fun s => f (g s)) (fun q =>
      (h.2 q).continuousAt.comp gd.continuous.continuousAt),?_⟩
    dsimp [α,β]
    rw [back_send,h.1,gl]
  have right : ∀ᶠ y in 𝓝 (α 0), ContinuousAt β y ∧ α (β y) = y := by
    rw [zero,← za]
    have mem : send C a ∈ Set.range (send C) := Set.mem_range_self _
    let z := fun y => (Branch.vars n (back C y),back C y P.x)
    have t : Tendsto z (𝓝 (send C a)) (𝓝 (v,a P.x)) := by
      have ct : ContinuousAt z (send C a) := (vars_cont C mem).prodMk (back_cont C mem P.x)
      have e : z (send C a) = (v,a P.x) := by simp [z,back_send,v]
      exact e ▸ ct.tendsto
    filter_upwards [(open_range C).mem_nhds mem,t.eventually loc] with y hy h
    refine ⟨rd.continuous.continuousAt.comp (vars_cont C hy),?_⟩
    have l : f (Branch.vars n (back C y)) = back C y := h (back C y) rfl rfl
    dsimp [α,β]
    rw [gr,l]
    obtain ⟨w,rfl⟩ := hy
    rw [back_send]
  obtain ⟨e,o,el,er⟩ := Opening.around α β left right
  refine ⟨⟨e,o,by rw [el,zero],?_,?_⟩⟩
  · intro F _ _ x p hz cp
    rw [el]
    apply chart_plot C (a := fun t => f (g (p t)))
    intro q
    have d : ContDiffAt ℂ 2 (fun z => f z q) (g (p x)) := by
      rw [hz,gz]
      exact localF.self_of_nhds.2 q
    exact (d.restrict_scalars ℝ).comp x (gd.contDiffAt.comp x cp)
  · intro F _ _ x p hz hp
    rw [er]
    exact rd.contDiffAt.comp x (vars_regular C hz hp)

theorem local_chart [CharZero K] (A : AV K) : Nonempty (Points.Local A) := by
  obtain ⟨C⟩ := Structure.obtain_patch A.geometric
    (up Ω (0 : A.Points)).left (up_hom (0 : A.Points))
  have c : Nonempty (Action.Germ A (Model.d A)) := by
    have h := build (A := A) (n := A.geometric.dim) C
    rwa [Structure.dimension] at h
  exact ⟨c.some.localChart⟩

#print axioms build
#print axioms local_chart
end Coleman.Origin
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Uniformization
open AV AV.Change AV.ExtensionPoints AV.Power Model Period Module
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Points.top
variable {K : Type} [Field K]

section
variable [CharZero K] [Algebra (AlgebraicClosure K) ℂ] (A : AV K)

def localChart : Points.Local A := (Origin.local_chart A).some

def manifold : Smooth.Manifold A ℂ := Points.manifold (localChart A)

/-- A single covering, normalized to have the integer coordinate lattice as kernel,
intertwines all geometric endomorphisms. -/
theorem cover : ∃ U : Analytic.TorusData A ℂ,
    IsCoveringMap U.exp ∧ U.map = (fun u => applyEnd ℂ u) :=
  Analytic.uniform (Smooth.atlas (manifold A))

def torus : Analytic.TorusData A ℂ := (cover A).choose
def integral : Betti A := Analytic.betti (torus A)

#print axioms localChart
#print axioms cover
#print axioms integral
end

@[instance_reducible] def embedding (K : Type) [Field K] [NumberField K] : Algebra (AlgebraicClosure K) ℂ :=
  let i : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  (i.toRingHom.comp (Constants.closure K).symm.toRingHom).toAlgebra

section
variable [NumberField K]

def betti (A : AV K) : Betti A :=
  let _ := embedding K
  integral A

theorem torsion (A : AV K) (m : ℕ) (hm : 0 < m) :
    Nonempty ((Fin (2*A.dim) → ZMod m) ≃+ A.torsion m) ∧
    Nat.card (A.torsion m) = m ^ (2*A.dim) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ⟨⟨((betti A).compare hm).point⟩,(betti A).degreeT⟩

theorem rank : IntegralRank := by
  apply rank_of_representation
  intro F _ _ Z
  exact ⟨(betti Z).t.toAddMonoidHom,(betti Z).faithful⟩

theorem descent : AV.Descent := descent_of_rank rank

theorem field_bound (A : AV K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L),
      finrank ℚ L ≤ enlargedDegree A.dim (finrank ℚ K) ∧ (A.extendField i).dim = A.dim ∧
      Nonempty (A.geometric.EndRing ≃+* (A.extendField i).EndRing) := by
  obtain ⟨r,hr,⟨b⟩⟩ := rank K A
  obtain ⟨L,f,nf,i,bnd,dim,iso⟩ := field_for_basis (A := A) b
  refine ⟨L,f,nf,i,bnd.trans (Nat.mul_le_mul_left _ ?_),dim,iso⟩
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) hr) r).trans
    (Nat.pow_le_pow_right (pow_pos (by decide : 0 < 3) _) hr)

#print axioms betti
#print axioms torsion
#print axioms rank
#print axioms descent
#print axioms field_bound
end
end Coleman.Uniformization
end
