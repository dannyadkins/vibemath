import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Implicit
open Filter Topology
variable {n : ℕ}
local notation "E" => Fin n → ℂ

/-- Solve one equation near a simple root, retaining both local inverse identities. -/
theorem simple (f : (E) × ℂ → ℂ) (x : E) (y d : ℂ)
    (h : f (x,y) = 0) (reg : ContDiffAt ℂ 2 f (x,y))
    (dy : HasDerivAt (fun z => f (x,z)) d y) (nz : d ≠ 0) :
    ∃ g : (E) → ℂ, g x = y ∧ ContDiffAt ℂ 2 g x ∧
    (∀ᶠ z in 𝓝 x, f (z,g z) = 0) ∧
    ∀ᶠ z in 𝓝 (x,y), f z = 0 → g z.1 = z.2 := by
  let L := fderiv ℂ f (x,y)
  have hl : HasFDerivAt f L (x,y) := (reg.differentiableAt (by norm_num)).hasFDerivAt
  have eq := (hl.comp y (hasFDerivAt_prodMk_right x y)).unique dy.hasFDerivAt
  have val (c : ℂ) : L (0,c) = c * d :=
    DFunLike.congr_fun eq c
  let M := (ContinuousLinearMap.fst ℂ (E) ℂ).prod L
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    rintro ⟨z,c⟩ e
    have h₁ : z = 0 := congrArg Prod.fst e
    subst z
    have h₂ : L (0,c) = 0 := congrArg Prod.snd e
    rw [val] at h₂
    rw [(mul_eq_zero.mp h₂).resolve_right nz]
    rfl
  let B := (LinearEquiv.ofInjectiveEndo M.toLinearMap inj).toContinuousLinearEquiv
  let G := fun z : (E) × ℂ => (z.1,f z)
  have hg : ContDiffAt ℂ 2 G (x,y) := contDiffAt_fst.prodMk reg
  have hb : HasFDerivAt G (B : ((E) × ℂ) →L[ℂ] ((E) × ℂ)) (x,y) :=
    hasFDerivAt_fst.prodMk hl
  let e := hg.toOpenPartialHomeomorph G hb (by norm_num)
  have hs : (x,y) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hb (by norm_num)
  have image : e (x,y) = (x,0) := Prod.ext rfl h
  have ht : (x,0) ∈ e.target := image ▸ e.map_source hs
  have hz : e.symm (x,0) = (x,y) := by rw [← image,e.left_inv hs]
  have iv : ContDiffAt ℂ 2 e.symm (x,0) := by
    rw [← image]
    exact hg.to_localInverse hb (by norm_num)
  let a := fun w : (E) => (w,(0 : ℂ))
  have ha : ContDiffAt ℂ 2 a x := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun z => (e.symm (a z)).2,congrArg Prod.snd hz,(iv.comp x ha).snd,?_,?_⟩
  · filter_upwards [ha.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with z hz'
    have u : G (e.symm (a z)) = a z := e.right_inv hz'
    have first : (e.symm (a z)).1 = z := congrArg Prod.fst u
    have second : f (e.symm (a z)) = 0 := congrArg Prod.snd u
    exact (congrArg f (Prod.ext first.symm rfl : (z,(e.symm (a z)).2) = e.symm (a z))).trans second
  filter_upwards [e.open_source.mem_nhds hs] with z hzs hf
  have ez : a z.1 = e z := Prod.ext rfl hf.symm
  exact congrArg Prod.snd ((congrArg e.symm ez).trans (e.left_inv hzs))

#print axioms simple

variable {K : Type} [Field K] [Algebra K ℂ]
local notation "M" => MvPolynomial (Fin n) K

def evaluate (p : Polynomial M) (z : (E) × ℂ) :=
  p.eval₂ (MvPolynomial.aeval z.1).toRingHom z.2

theorem coefficients (p : M) :
    ContDiff ℂ 2 (fun z : (E) × ℂ => (MvPolynomial.aeval z.1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact contDiff_const
  | add p q h k =>
    simp only [map_add]
    exact h.add k
  | mul_X p i h =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact h.mul ((contDiff_apply ℂ (fun _ : Fin n => ℂ) i).comp contDiff_fst)

theorem differentiable (p : Polynomial M) : ContDiff ℂ 2 (evaluate p) := by
  unfold evaluate
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval₂_C]
    exact coefficients a
  | add p q h k =>
    simp only [Polynomial.eval₂_add]
    exact h.add k
  | monomial i a h =>
    rw [pow_succ,← mul_assoc]
    simp only [Polynomial.eval₂_mul_X]
    exact h.mul contDiff_snd

theorem dy (p : Polynomial M) (z : E) (w : ℂ) :
    HasDerivAt (fun t => evaluate p (z,t)) (evaluate p.derivative (z,w)) w := by
  let i : M →+* ℂ := (MvPolynomial.aeval z).toRingHom
  let _ := i.toAlgebra
  exact p.hasDerivAt_aeval w

theorem solve (p : Polynomial M) (z : E) (w : ℂ)
    (root : evaluate p (z,w) = 0) (nz : evaluate p.derivative (z,w) ≠ 0) :
    ∃ g : (E) → ℂ, g z = w ∧ ContDiffAt ℂ 2 g z ∧
    (∀ᶠ t in 𝓝 z, evaluate p (t,g t) = 0) ∧
    ∀ᶠ t in 𝓝 (z,w), evaluate p t = 0 → g t.1 = t.2 :=
  simple (evaluate p) z w _ root (differentiable p).contDiffAt (dy p z w) nz

#print axioms solve
end Coleman.Implicit
end
set_option autoImplicit false
noncomputable section
namespace Coleman.Branch
open Filter Topology Implicit

variable {n : ℕ} {K S : Type} [Field K] [Algebra K ℂ] [CommRing S] [Algebra K S]
local notation "E" => Fin n → ℂ
local notation "M" => MvPolynomial (Fin n) K
variable [Algebra (MvPolynomial (Fin n) K) S] [IsScalarTower K (MvPolynomial (Fin n) K) S]
variable (P : StandardEtalePresentation (MvPolynomial (Fin n) K) S)

def vars (n : ℕ) [Algebra (MvPolynomial (Fin n) K) S] (a : S →ₐ[K] ℂ) (i : Fin n) : ℂ :=
  a (algebraMap (MvPolynomial (Fin n) K) S (MvPolynomial.X i))

theorem coeff (a : S →ₐ[K] ℂ) (p : M) :
    a (algebraMap M S p) = (MvPolynomial.aeval (vars n a)) p := by
  have h : a.comp (IsScalarTower.toAlgHom K M S) = MvPolynomial.aeval (vars n a) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h p

theorem eq (a : S →ₐ[K] ℂ) (p : Polynomial M) :
    a (p.aeval P.x) = evaluate p (vars n a, a P.x) := by
  let h : M →+* ℂ := (MvPolynomial.aeval (vars n a)).toRingHom
  let _ := h.toAlgebra
  let b : S →ₐ[M] ℂ := { a.toRingHom with commutes' := coeff a }
  exact (Polynomial.aeval_algHom_apply b P.x p).symm

theorem root (a : S →ₐ[K] ℂ) : evaluate P.f (vars n a, a P.x) = 0 := by
  rw [← eq, P.hasMap.1, map_zero]

theorem good (a : S →ₐ[K] ℂ) : evaluate P.g (vars n a, a P.x) ≠ 0 := by
  rw [← eq]
  exact (P.hasMap.2.map a).ne_zero

theorem nonsingular (a : S →ₐ[K] ℂ) :
    evaluate P.f.derivative (vars n a, a P.x) ≠ 0 := by
  rw [← eq]
  exact ((P.hasMap.isUnit_derivative_f).map a).ne_zero

theorem rational (r : S) : ∃ (p : Polynomial M) (d : ℕ), ∀ a : S →ₐ[K] ℂ,
    a r = evaluate p (vars n a, a P.x) / evaluate P.g (vars n a, a P.x) ^ d := by
  obtain ⟨p,d,h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x r
  refine ⟨p,d,fun a => (eq_div_iff (pow_ne_zero d (good P a))).mpr ?_⟩
  rw [← eq, ← eq, ← map_pow, ← map_mul, h]

theorem separate {a b : S →ₐ[K] ℂ} (h : vars n a = vars n b) (k : a P.x = b P.x) :
    a = b := by
  apply AlgHom.ext
  intro r
  obtain ⟨_,_,l⟩ := rational P r
  rw [l a, l b, h, k]

theorem lift (z : E) (w : ℂ) (h : evaluate P.f (z,w) = 0)
    (k : evaluate P.g (z,w) ≠ 0) :
    ∃ a : S →ₐ[K] ℂ, vars n a = z ∧ a P.x = w := by
  let i : M →ₐ[K] ℂ := MvPolynomial.aeval z
  let _ := i.toRingHom.toAlgebra
  let _ : IsScalarTower K M ℂ := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have e : P.P.HasMap w := ⟨h,isUnit_iff_ne_zero.mpr k⟩
  let a := (P.P.lift w e).comp P.equivRing.toAlgHom
  refine ⟨a.restrictScalars K,?_,?_⟩
  · funext j
    change a (algebraMap M S (MvPolynomial.X j)) = _
    rw [a.commutes]
    exact MvPolynomial.aeval_X z j
  · change P.P.lift w e (P.equivRing P.x) = w
    rw [P.equivRing_x,P.P.lift_X]

#print axioms rational
#print axioms separate
#print axioms lift

/-- All regular functions are smooth on the same neighborhood, including
when the set of regular functions is infinite. The last condition
characterizes the branch in a neighborhood in the ambient space. -/
theorem parameterize (a : S →ₐ[K] ℂ) :
    ∃ f : (E) → (S →ₐ[K] ℂ), f (vars n a) = a ∧
    (∀ᶠ z in 𝓝 (vars n a), vars n (f z) = z ∧
      ∀ r : S, ContDiffAt ℂ 2 (fun t => f t r) z) ∧
    ∀ᶠ u in 𝓝 (vars n a,a P.x), ∀ b : S →ₐ[K] ℂ,
      vars n b = u.1 → b P.x = u.2 → f u.1 = b := by
  obtain ⟨g,hg,dg,rt,un⟩ := solve P.f (vars n a) (a P.x) (root P a) (nonsingular P a)
  let t := fun z : (E) => (z,g z)
  have ct : ContDiffAt ℂ 2 t (vars n a) := contDiffAt_id.prodMk dg
  have ne : evaluate P.g (t (vars n a)) ≠ 0 := by
    dsimp [t]
    rw [hg]
    exact good P a
  have nz := ((differentiable P.g).continuous.continuousAt.comp ct.continuousAt).eventually_ne ne
  have ex : ∀ᶠ z in 𝓝 (vars n a), ∃ b : S →ₐ[K] ℂ, vars n b = z ∧ b P.x = g z := by
    filter_upwards [rt,nz] with z h k
    exact lift P z (g z) h k
  classical
  let f := fun z : (E) => if h : ∃ b : S →ₐ[K] ℂ, vars n b = z ∧ b P.x = g z then
    Classical.choose h else a
  have valid : ∀ᶠ z in 𝓝 (vars n a), vars n (f z) = z ∧ f z P.x = g z := by
    filter_upwards [ex] with z h
    dsimp [f]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨f,separate P valid.self_of_nhds.1 (valid.self_of_nhds.2.trans hg),?_,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr valid,ct.eventually (by simp),nz] with z h k l
    refine ⟨h.self_of_nhds.1,?_⟩
    intro r
    obtain ⟨p,d,e⟩ := rational P r
    have dp := (differentiable p).contDiffAt.comp z k
    have dh := (differentiable P.g).contDiffAt.comp z k
    apply (dp.div (dh.pow d) (pow_ne_zero d l)).congr_of_eventuallyEq
    filter_upwards [h] with w hw
    change f w r = evaluate p (w,g w) / evaluate P.g (w,g w) ^ d
    rw [e,hw.1,hw.2]
  filter_upwards [un,continuousAt_fst.preimage_mem_nhds valid] with u hu hv b hb k
  have e : evaluate P.f u = 0 := by
    have ee := root P b
    rw [hb,k] at ee
    exact ee
  have hh : vars n (f u.1) = u.1 ∧ f u.1 P.x = g u.1 := hv
  exact separate P (hh.1.trans hb.symm) (hh.2.trans ((hu e).trans k.symm))

#print axioms parameterize
end Coleman.Branch
end
set_option autoImplicit false
noncomputable section
namespace Coleman.Opening
open Filter Topology
variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]

theorem around {x : E} (f : E → Y) (g : Y → E)
    (h : ∀ᶠ t in 𝓝 x, ContinuousAt f t ∧ g (f t) = t)
    (k : ∀ᶠ y in 𝓝 (f x), ContinuousAt g y ∧ f (g y) = y) :
    ∃ e : OpenPartialHomeomorph E Y, x ∈ e.source ∧ (e : E → Y) = f ∧
      (e.symm : Y → E) = g := by
  obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp h
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp k
  have oc : IsOpen (V ∩ f ⁻¹' W) := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun t ht => inter_mem (oV.mem_nhds ht.1)
      ((hV ht.1).1.preimage_mem_nhds (oW.mem_nhds ht.2))
  have od : IsOpen (W ∩ g ⁻¹' V) := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun t ht => inter_mem (oW.mem_nhds ht.1)
      ((hW ht.1).1.preimage_mem_nhds (oV.mem_nhds ht.2))
  let e : OpenPartialHomeomorph E Y := {
    toFun := f
    invFun := g
    source := V ∩ f ⁻¹' W
    target := W ∩ g ⁻¹' V
    map_source' := fun t ht => ⟨ht.2,show g (f t) ∈ V by rw [(hV ht.1).2];exact ht.1⟩
    map_target' := fun t ht => ⟨ht.2,show f (g t) ∈ W by rw [(hW ht.1).2];exact ht.1⟩
    left_inv' := fun _ ht => (hV ht.1).2
    right_inv' := fun _ ht => (hW ht.1).2
    open_source := oc
    open_target := od
    continuousOn_toFun := fun _ ht => (hV ht.1).1.continuousWithinAt
    continuousOn_invFun := fun _ ht => (hW ht.1).1.continuousWithinAt }
  exact ⟨e,⟨mV,mW⟩,rfl,rfl⟩

#print axioms around
end Coleman.Opening
end
