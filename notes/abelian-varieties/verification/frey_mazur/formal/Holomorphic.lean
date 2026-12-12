import frey_mazur.formal.ComplexJet
import frey_mazur.formal.Cross

set_option autoImplicit false
noncomputable section
namespace Coleman.Holomorphic
open CategoryTheory AlgebraicGeometry AV AV.ExtensionPoints AV.Change Topology Filter
  Period Origin
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] {A B : AV K} {n : ℕ}
local notation "Ω" => AlgebraicClosure K
local notation "Y" => Values A ℂ
local notation "E" => Fin n → ℂ

variable (C : Patch A n)
local instance : Algebra Ω (carrier C) := C.alg
local instance : Algebra (MvPolynomial (Fin n) Ω) (carrier C) := C.poly
local instance : IsScalarTower Ω (MvPolynomial (Fin n) Ω) (carrier C) := C.tower
local instance : Algebra.IsStandardEtale (MvPolynomial (Fin n) Ω) (carrier C) := C.std
local instance : IsOpenImmersion (inclusion C) := C.op

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {x : F}

def Plot (x : F) (p : F → Y) : Prop :=
  ∃ a : Spec (.of (ComplexJet.ring x)) ⟶ A.geometric.G.X.left,
    ∀ t, ComplexJet.family a t = Points.forget A ℂ (p t)

theorem Plot.map {p : F → Y} (h : Plot x p) (f : A.geometric.Hom B.geometric) :
    Plot x (fun t => Cross.map f (p t)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a ≫ (AV.raw f).hom.hom.left,fun t => ?_⟩
  rw [ComplexJet.family,← Category.assoc,← ComplexJet.family,ha]
  rfl

theorem enter (a : F → ((carrier C) →ₐ[Ω] ℂ)) (h : ∀ r, ContDiffAt ℂ 2 (fun t => a t r) x) :
    Plot x (fun t => send C (a t)) := by
  obtain ⟨b,e⟩ := ComplexJet.assemble (R := (carrier C)) a h
  refine ⟨b ≫ (inclusion C),fun t => ?_⟩
  rw [ComplexJet.family,← Category.assoc,← ComplexJet.family,e]
  rfl

theorem regular {p : F → Y} (hz : p x = 0) (hp : Plot x p) (r : (carrier C)) :
    ContDiffAt ℂ 2 (fun t => back C (p t) r) x := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨z,hz'⟩ := contains C
  have e : point C z ≫ (inclusion C) = ComplexJet.family a x := by
    rw [ha,hz,← hz']
    rfl
  obtain ⟨b,hb⟩ := ComplexJet.coordinates (inclusion C) a _ e
  apply (ComplexJet.regular b r).congr_of_eventuallyEq
  filter_upwards [hb] with t ht
  have l := ht.trans (ha t)
  obtain ⟨w,hw⟩ := decode C _ _ l
  have h : ComplexJet.family b t = point C w := (cancel_mono (inclusion C)).mp
    (l.trans (congrArg (Points.forget A ℂ) hw.symm))
  rw [h,Origin.read,← hw,back_send]

theorem leave {p : F → Y} (hz : p x = 0) (hp : Plot x p) :
    ContDiffAt ℂ 2 (fun t => Branch.vars n (back C (p t))) x :=
  contDiffAt_pi.mpr fun _ => regular C hz hp _
end


#print axioms Plot.map
#print axioms enter
#print axioms leave

structure Atlas (A : AV K) (n : ℕ) extends Action.Germ A (2*n) where
  input : Plot (0 : Fin n → ℂ) (fun z => e ((complexSpace n).symm z))
  output : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {x : F}
    {p : F → Values A ℂ}, p x = 0 → Plot x p →
      ContDiffAt ℂ 2 (fun t => complexSpace n (e.symm (p t))) x

include C in
theorem complex_chart : Nonempty (Atlas A n) := by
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
  refine ⟨⟨⟨e,o,by rw [el,zero],?_,?_⟩,?_,?_⟩⟩
  · intro F _ _ x p hz cp
    rw [el]
    apply Origin.chart_plot C (a := fun t => f (g (p t)))
    intro q
    have d : ContDiffAt ℂ 2 (fun z => f z q) (g (p x)) := by
      rw [hz,gz]
      exact localF.self_of_nhds.2 q
    exact (d.restrict_scalars ℝ).comp x (gd.contDiffAt.comp x cp)
  · intro F _ _ x p hz hp
    rw [er]
    exact rd.contDiffAt.comp x (Origin.vars_regular C hz hp)
  · rw [el]
    change Plot (0 : E) (fun z => send C (f (v + L (L.symm z))))
    simp only [L.apply_symm_apply]
    apply enter C (a := fun t => f (v+t))
    intro q
    have p : ContDiffAt ℂ 2 (fun z => f z q) (v+0) := by
      rw [add_zero]
      exact localF.self_of_nhds.2 q
    exact p.comp 0 (contDiffAt_const.add contDiffAt_id)
  · intro F _ _ x p hz hp
    rw [er]
    change ContDiffAt ℂ 2 (fun t => L (L.symm (Branch.vars n (back C (p t)) - v))) x
    simp only [L.apply_symm_apply]
    exact (leave C hz hp).sub contDiffAt_const

#print axioms complex_chart

variable [CharZero K]

theorem charts (A : AV K) : Nonempty (Atlas A A.dim) := by
  obtain ⟨C⟩ := Structure.obtain_patch A.geometric
    (up Ω (0 : A.Points)).left (up_hom (0 : A.Points))
  have h := complex_chart (A := A) (n := A.geometric.dim) C
  rwa [Structure.dimension] at h

def atlas (A : AV K) := (charts A).some

abbrev V (A : AV K) := Fin A.dim → ℂ

def param (A : AV K) (z : V A) := (atlas A).e ((complexSpace A.dim).symm z)

def coords (A : AV K) (x : Values A ℂ) := complexSpace A.dim ((atlas A).e.symm x)

theorem zero (A : AV K) : param A 0 = 0 := by rw [param,map_zero,(atlas A).zero]

theorem coords_zero (A : AV K) : coords A 0 = 0 := by
  rw [coords,← (atlas A).zero,(atlas A).e.left_inv (atlas A).o,map_zero]

theorem recover (A : AV K) : ∀ᶠ x in 𝓝 (0 : Values A ℂ), param A (coords A x) = x := by
  have h := (atlas A).e.open_target.mem_nhds ((atlas A).e.map_source (atlas A).o)
  rw [(atlas A).zero] at h
  filter_upwards [h] with x hx
  rw [param,coords,ContinuousLinearEquiv.symm_apply_apply,(atlas A).e.right_inv hx]

def localMap (f : A.geometric.Hom B.geometric) (z : V A) : V B :=
  coords B (Cross.map f (param A z))

theorem holomorphic (f : A.geometric.Hom B.geometric) :
    ContDiffAt ℂ 2 (localMap f) 0 :=
  (atlas B).output (p := fun z => Cross.map f (param A z))
    (by rw [zero,map_zero]) ((atlas A).input.map f)

#print axioms charts
#print axioms recover
#print axioms holomorphic
end Coleman.Holomorphic
end
