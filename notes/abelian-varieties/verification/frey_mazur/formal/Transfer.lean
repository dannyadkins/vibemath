import frey_mazur.formal.Orders
import frey_mazur.TraceBound
import frey_mazur.RankGrowth
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.NumberTheory.NumberField.Basic

/-!
# From marked quotient data to integral Tate maps and Coleman finiteness

Conditional on the supplied Count statement, plus hypotheses specified below.

* `AV.transfer` uses `AV.Geometry`. It gives the integral finite-level Tate
  statements, the isogeny implication, and bounded trace discriminants.
* `finite_principal` classifies the integral rings by bounded tables and residues.
* `AV.coleman` only uses Count, Covers and the idempotent theorem proved
  here using `Orders.from_dual`.
* `AV.geometric_coleman` additionally uses `AV.Descent` and the same geometry
  at the enlarged field degree. The finite-image size bound is proved here.

The live geometric obligations are `Quotients`, `LocalModels`, `Principal`,
`AV.GraphModel`, `AV.ProductModel`, `AV.Multiplication`, `AV.Factors`, and `AV.Descent`.
The structures record consequences of the geometric constructions. They do
not construct the moduli spaces or prove the comparison theorems. In
particular `Principal` is a predicate on trace data, not a definition of
a principal polarization. See SCOPE.md for the intended instantiations.
-/

set_option autoImplicit false

noncomputable section
namespace Coleman
open Matrix Module

variable {R S : Type*} [Ring R] [Ring S] {D : ℕ}

/-- The trace-dual quotient is killed by D, in terms of integral functionals. -/
def DualBound (T : R →+ ℤ) (D : ℕ) : Prop :=
  ∀ L : R →+ ℤ, ∃ w : R, ∀ z, T (w * z) = D • L z

def Separates (T : R →+ ℤ) : Prop := ∀ x, (∀ y, T (x * y) = 0) → x = 0

theorem DualBound.corner {T : R →+ ℤ} (h : DualBound T D)
    (t : S →+ ℤ) (project : R →+ S) (include' : S →+ R)
    (left : Function.LeftInverse project include')
    (block : ∀ w x, T (w * include' x) = t (project w * x)) : DualBound t D := by
  intro L
  obtain ⟨w,hw⟩ := h (L.comp project)
  exact ⟨project w, fun z => by rw [← block, hw, AddMonoidHom.comp_apply, left z]⟩

/-- A lattice retraction in the realization need not be an algebraic morphism. -/
theorem DualBound.split {T : R →+ ℤ} (h : DualBound T D) (sep : Separates T)
    (ρ : R →+* S) (tr : S →+ ℤ) (agree : ∀ x, tr (ρ x) = T x)
    (i b : R) (s : S) (hs : s * ρ i = ρ b) :
    ∃ w, w * i = D • b := by
  let L : R →+ ℤ := tr.comp ((AddMonoidHom.mulLeft s).comp ρ.toAddMonoidHom)
  obtain ⟨w,hw⟩ := h L
  refine ⟨w, sub_eq_zero.mp (sep _ fun x => ?_)⟩
  have hx : L (i * x) = T (b * x) := by
    change tr (s * ρ (i * x)) = _
    rw [map_mul ρ, ← mul_assoc, hs, ← map_mul ρ, agree]
  rw [sub_mul, map_sub, mul_assoc, hw, hx, smul_mul_assoc, map_nsmul, sub_self]


/-- Divisibility on the domain is the criterion for extension of an
integer-valued functional through a homomorphism of lattices. -/
private theorem extend_aux (f : R →ₗ[ℤ] R) (u : R →+ ℤ)
    (div : ∀ (m : ℕ), 0 < m → ∀ x y, f x = m • y → (m : ℤ) ∣ u x)
    {r k : ℕ} (B : Basis (Fin r) ℤ R) (A : Basis (Fin k) ℤ (LinearMap.range f))
    (ι : Fin k ↪ Fin r) (a : Fin k → ℤ) (diag : ∀ j, (A j).val = a j • B (ι j)) :
    ∃ L : R →+ ℤ, ∀ x, L (f x) = u x := by
  classical
  have kill (x : R) (hx : f x = 0) : u x = 0 := by
    by_contra nz
    have hd := div ((u x).natAbs + 1) (Nat.succ_pos _) x 0 (by rw [hx,smul_zero])
    have le := Int.natAbs_le_of_dvd_ne_zero hd nz
    omega
  choose t ht using fun j => (A j).property
  have pre (j) : a j ∣ u (t j) := by
    have ne : a j ≠ 0 := by
      intro eq
      exact A.ne_zero j (Subtype.ext ((diag j).trans (by rw [eq,zero_smul]; rfl)))
    have h : f (t j) = a j • B (ι j) := (ht j).trans (diag j)
    have p := Int.natAbs_pos.mpr ne
    rw [← abs_dvd, ← Int.natCast_natAbs]
    rcases abs_choice (a j) with e|e
    · apply div _ p _ (B (ι j))
      rw [h,← natCast_zsmul,Int.natCast_natAbs,e]
    · apply div _ p _ (-B (ι j))
      rw [h,← natCast_zsmul,Int.natCast_natAbs,e,neg_smul,smul_neg,neg_neg]
  choose v hv using pre
  let y : Fin r → ℤ := Function.extend ι v (fun _ => 0)
  let L := B.constr ℤ y
  let lift := A.constr ℤ t
  have right : f.comp lift = (LinearMap.range f).subtype := by
    apply A.ext
    intro j
    change f (lift (A j)) = (A j).val
    rw [show lift (A j) = t j from A.constr_basis ℤ t j]
    exact ht j
  have agree : L.comp (LinearMap.range f).subtype = u.toIntLinearMap.comp lift := by
    apply A.ext
    intro j
    change L (A j).val = u (lift (A j))
    have hi : L (B (ι j)) = v j :=
      (B.constr_basis ℤ y (ι j)).trans (ι.injective.extend_apply v _ j)
    rw [show lift (A j) = t j from A.constr_basis ℤ t j,diag,map_smul,hi,hv,smul_eq_mul]
  refine ⟨L.toAddMonoidHom,fun x => ?_⟩
  let z : LinearMap.range f := ⟨f x,x,rfl⟩
  have hf : f (lift z) = f x := DFunLike.congr_fun right z
  have he : L (f x) = u (lift z) := DFunLike.congr_fun agree z
  exact he.trans (sub_eq_zero.mp ((map_sub u _ _).symm.trans
    (kill (lift z - x) (by rw [map_sub,hf,sub_self]))))

theorem DualBound.divide {T : R →+ ℤ} (h : DualBound T D) (sep : Separates T)
    {r : ℕ} (B : Basis (Fin r) ℤ R) (i b : R)
    (div : ∀ (m : ℕ), 0 < m → ∀ x y, i*x = m • y → ∃ z, b*x = m • z) :
    ∃ w, w*i = D • b := by
  let f := LinearMap.mulLeft ℤ i
  let u := T.comp (AddMonoidHom.mulLeft b)
  let sn := (Submodule.smithNormalForm B (LinearMap.range f)).2
  have hd (m : ℕ) (hm : 0 < m) (x y : R) (eq : f x = m • y) : (m : ℤ) ∣ u x := by
    obtain ⟨z,hz⟩ := div m hm x y eq
    change (m : ℤ) ∣ T (b*x)
    rw [hz,map_nsmul,nsmul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨L,hL⟩ := extend_aux f u hd sn.bM sn.bN sn.f sn.a sn.snf
  obtain ⟨w,hw⟩ := h L
  refine ⟨w,sub_eq_zero.mp (sep _ fun x => ?_)⟩
  have hx : L (i*x) = T (b*x) := hL x
  rw [sub_mul,map_sub,mul_assoc,hw,hx,smul_mul_assoc,map_nsmul,sub_self]

#print axioms DualBound.divide


section Scalar
variable {S : Type} [Ring S] {r n d : ℕ}

/-- A nonzero scalar residue forces injectivity even for composite n.
Reduce d modulo n. A nonzero kernel element would give a shorter one. -/
theorem scalar_regular (b : Basis (Fin r) ℤ S) (hn : 0 < n) (hd : ¬ n ∣ d)
    (x y : S) (eq : x - d • (1:S) = n • y) :
    ∀ z : S, x*z = 0 → z = 0 := by
  let _ : Module.Free ℤ S := Module.Free.of_basis b
  let m := d % n
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have lt : m < n := Nat.mod_lt _ hn
  intro z
  induction z using (measure (Orders.ht b)).wf.induction with
  | h z ih =>
    intro hz
    by_contra nz
    let t := -(y*z) - (d/n) • z
    have e : n • t = m • z := by
      have he := congrArg (fun a => a*z) eq
      change (x - d • (1:S)) * z = (n • y) * z at he
      rw [sub_mul,hz,smul_mul_assoc,one_mul,zero_sub,smul_mul_assoc] at he
      dsimp only [t]
      rw [smul_sub,smul_neg,← he,neg_neg,← mul_smul]
      exact sub_eq_iff_eq_add.mpr (by rw [← add_smul,Nat.mod_add_div])
    have small : Orders.ht b t < Orders.ht b z := by
      have pos := Orders.ht_pos b nz
      have mulht (a : ℕ) (v : S) : Orders.ht b (a • v) = a * Orders.ht b v := by
        simp only [Orders.ht,Finset.mul_sup₀,map_nsmul]
        simp only [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
      have q := congrArg (Orders.ht b) e
      rw [mulht,mulht] at q
      exact Nat.lt_of_mul_lt_mul_left (q.trans_lt (Nat.mul_lt_mul_of_pos_right lt pos))
    have zero : x*t = 0 := Orders.unscale hn (by
      rw [← mul_smul_comm,e,mul_smul_comm,hz,smul_zero])
    have ht := ih t small zero
    exact nz (Orders.unscale hm (by rw [← e,ht,smul_zero]))

theorem scaled_inverse (b : Basis (Fin r) ℤ S) (x : S)
    (regular : ∀ z, x*z = 0 → z = 0) :
    ∃ (m : ℕ) (v : S), 0 < m ∧ x*v = m • (1:S) ∧ v*x = m • (1:S) := by
  let f := LinearMap.mulLeft ℤ x
  let M := LinearMap.toMatrix b b f
  have act (z) : M *ᵥ b.equivFun z = b.equivFun (x*z) :=
    LinearMap.toMatrix_mulVec_repr b b f z
  have nz : M.det ≠ 0 := by
    intro he
    obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨z,rfl⟩ := b.equivFun.surjective w
    rw [act] at hz
    have zero := regular z (b.equivFun.injective (hz.trans (map_zero _).symm))
    exact hw (by rw [zero,map_zero])
  obtain ⟨v,hv⟩ := b.equivFun.surjective (M.cramer (b.equivFun 1))
  have inv : x*v = M.det • (1:S) := by
    apply b.equivFun.injective
    rw [← act,hv,Matrix.mulVec_cramer,map_smul]
  have back : v*x = M.det • (1:S) := by
    apply sub_eq_zero.mp
    apply regular
    rw [mul_sub,← mul_assoc,inv,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_self]
  rcases abs_choice M.det with h|h
  · exact ⟨_,v,Int.natAbs_pos.mpr nz,by rw [← natCast_zsmul,Int.natCast_natAbs,h,inv],
      by rw [← natCast_zsmul,Int.natCast_natAbs,h,back]⟩
  · exact ⟨_,-v,Int.natAbs_pos.mpr nz,by rw [← natCast_zsmul,Int.natCast_natAbs,h,
      mul_neg,inv,neg_smul],by rw [← natCast_zsmul,Int.natCast_natAbs,h,neg_mul,back,neg_smul]⟩

#print axioms scalar_regular
#print axioms scaled_inverse

end Scalar

theorem DualBound.discriminant {T : R →+ ℤ} (h : DualBound T D)
    {J : Type*} [Fintype J] [DecidableEq J] (a : Basis J ℤ R) :
    (traceMatrix T a).det ∣ (D : ℤ) ^ Fintype.card J := by
  choose w hw using fun j => h (a.coord j).toAddMonoidHom
  let M : Matrix J J ℤ := Matrix.of fun i j => a.repr (w j) i
  have prod : traceMatrix T a * M = (D : ℤ) • (1 : Matrix J J ℤ) := by
    ext i j
    have row : (traceMatrix T a * M) i j = T (w j * a i) := by
      conv => rhs; rw [← a.sum_repr (w j)]
      simp only [Matrix.mul_apply, traceMatrix, M, of_apply, Finset.sum_mul, smul_mul_assoc,
        map_sum, map_zsmul]
      simp only [zsmul_eq_mul, Int.cast_id, mul_comm]
    rw [row, hw]
    change D • (a.repr (a i) j) = _
    simp [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  refine ⟨M.det, ?_⟩
  rw [← Matrix.det_mul, prod, Matrix.det_smul, Matrix.det_one, mul_one]

#print axioms DualBound.discriminant
#print axioms DualBound.split
#print axioms DualBound.corner
end Coleman
end

noncomputable section
open Module Matrix
namespace Coleman

variable {R V J : Type*} [Ring R] [AddCommGroup V] [Module ℚ V]

/-- A rationally spanning family detects every integral additive functional. -/
theorem detect (ι : R →+ V) (inj : Function.Injective ι) (a : J → R)
    (sp : Submodule.span ℚ (Set.range (ι ∘ a)) = ⊤) (L : R →+ ℤ)
    (hz : ∀ j, L (a j) = 0) (x : R) : L x = 0 := by
  have aux : ∀ y ∈ Submodule.span ℚ (Set.range (ι ∘ a)),
      ∃ n : ℤ, n ≠ 0 ∧ ∃ z, L z = 0 ∧ ι z = n • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      exact ⟨1, one_ne_zero, a j, hz j, by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, by simp, by simp⟩
    | add y w _ _ ih jh =>
      obtain ⟨n,hn,z,hz',he⟩ := ih
      obtain ⟨m,hm,u,hu,hf⟩ := jh
      refine ⟨n*m, mul_ne_zero hn hm, m • z + n • u, by rw [map_add,map_zsmul,map_zsmul,hu,hz',smul_zero,smul_zero,add_zero], ?_⟩
      rw [map_add, map_zsmul, map_zsmul, he, hf, smul_add, ← mul_smul, ← mul_smul, mul_comm m]
    | smul q y _ ih =>
      obtain ⟨n,hn,z,hz',he⟩ := ih
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      have heq : (q.den : ℚ) * q = q.num := by
        rw [mul_comm, ← eq_div_iff hd, Rat.num_div_den]
      refine ⟨n * q.den, mul_ne_zero hn (by exact_mod_cast q.den_ne_zero),
        q.num • z, by rw [map_zsmul,hz',smul_zero], ?_⟩
      rw [map_zsmul, he, mul_smul, smul_comm, ← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ (q.den : ℤ), Int.cast_natCast, ← mul_smul, heq,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨n,hn,z,hz',he⟩ := aux (ι x) (by rw [sp]; trivial)
  have h := inj (he.trans (map_zsmul ι n x).symm)
  rw [h, map_zsmul, zsmul_eq_mul, Int.cast_id] at hz'
  exact (mul_eq_zero.mp hz').resolve_left hn

variable [Fintype J] [DecidableEq J]

theorem nonzero_gram (ι : R →+ V) (inj : Function.Injective ι) (a : J → R)
    (sp : Submodule.span ℚ (Set.range (ι ∘ a)) = ⊤)
    (li : LinearIndependent ℚ (ι ∘ a)) (T : R →+ ℤ) (sep : Separates T) :
    (traceMatrix T a).det ≠ 0 := by
  intro h
  obtain ⟨v,nv,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w := ∑ i, v i • a i
  have hw : w = 0 := by
    apply sep
    apply detect ι inj a sp (T.comp (AddMonoidHom.mulLeft w))
    intro j
    change T (w * a j) = 0
    have hj := congrFun hv j
    simp only [w, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    simpa only [mulVec, dotProduct, traceMatrix, of_apply, Pi.zero_apply, mul_comm] using hj
  have hw' : ∑ i, (v i : ℚ) • (ι ∘ a) i = 0 := by
    simpa only [w, map_sum, map_zsmul, map_zero, Function.comp_apply, Int.cast_smul_eq_zsmul]
      using congrArg ι hw
  apply nv
  funext i
  have hi := Fintype.linearIndependent_iff.mp li (fun j => (v j : ℚ)) hw' i
  exact_mod_cast hi

theorem dual_of_frame (ι : R →+ V) (inj : Function.Injective ι) (a : J → R)
    (sp : Submodule.span ℚ (Set.range (ι ∘ a)) = ⊤)
    (T : R →+ ℤ) (D : ℕ) (div : (traceMatrix T a).det ∣ (D : ℤ)) :
    DualBound T D := by
  intro L
  obtain ⟨c,hc⟩ := div
  let b := fun i => L (a i)
  let v := (traceMatrix T a).cramer b
  let w := ∑ i, v i • a i
  have row (j : J) : T (w * a j) = (traceMatrix T a).det * L (a j) := by
    have h := congrFun (Matrix.mulVec_cramer (traceMatrix T a) b) j
    simp only [w, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    simp only [mulVec, dotProduct, traceMatrix, of_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [v,b,traceMatrix,mul_comm] using h
  refine ⟨c • w, fun z => sub_eq_zero.mp ?_⟩
  let F : R →+ ℤ := T.comp (AddMonoidHom.mulLeft (c • w)) - D • L
  apply detect ι inj a sp F _ z
  intro j
  change T ((c • w) * a j) - D • L (a j) = 0
  rw [sub_eq_zero, smul_mul_assoc, map_zsmul, row, zsmul_eq_mul, nsmul_eq_mul, hc,
    mul_left_comm, mul_assoc, Int.cast_id]

def denominator (r h : ℕ) := Nat.factorial (Nat.factorial r * (h + 1) ^ r)

theorem gram_dvd (T : R →+ ℤ) (a : J → R) (r h : ℕ) (rank : Fintype.card J ≤ r)
    (bounded : ∀ i j, |T (a i * a j)| ≤ (h : ℤ)) (nz : (traceMatrix T a).det ≠ 0) :
    (traceMatrix T a).det ∣ (denominator r h : ℤ) := by
  have hd : |(traceMatrix T a).det| ≤ Nat.factorial (Fintype.card J) •
      (h : ℤ) ^ Fintype.card J :=
    Matrix.det_le (A := traceMatrix T a) (abv := AbsoluteValue.abs) (fun i j => bounded j i)
  rw [nsmul_eq_mul, ← Int.natCast_natAbs] at hd
  have bound : (traceMatrix T a).det.natAbs ≤
      Nat.factorial (Fintype.card J) * h ^ Fintype.card J := by exact_mod_cast hd
  have bound' : (traceMatrix T a).det.natAbs ≤ Nat.factorial r * (h+1)^r :=
    bound.trans (Nat.mul_le_mul (Nat.factorial_le rank)
      ((Nat.pow_le_pow_left (Nat.le_succ h) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos h) rank)))
  exact dvd_trans (Int.dvd_natAbs.mpr (dvd_refl _))
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr nz) bound'))

/-- The norm ball only has to span over the rationals. No short integral basis
or bound on a lattice index is required. -/
theorem short_dual [FiniteDimensional ℚ V] (ι : R →+ V) (inj : Function.Injective ι)
    (T : R →+ ℤ) (sep : Separates T) (s : Set R) (r h : ℕ) (rank : finrank ℚ V ≤ r)
    (bounded : ∀ x ∈ s, ∀ y ∈ s, |T (x * y)| ≤ (h : ℤ))
    (full : Submodule.span ℚ (ι '' s) = ⊤) : DualBound T (denominator r h) := by
  classical
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent ℚ (ι '' s)
  let _ : Fintype b := hli.set_finite_of_isNoetherian.fintype
  choose a ha hea using (fun i : b => hb i.property)
  have he : ι ∘ a = (Subtype.val : b → V) := funext hea
  have sp : Submodule.span ℚ (Set.range (ι ∘ a)) = ⊤ := by
    rw [he, Subtype.range_coe, hspan, full]
  apply dual_of_frame ι inj a sp
  apply gram_dvd _ _ _ _ (hli.fintype_card_le_finrank.trans rank)
    (fun i j => bounded _ (ha i) _ (ha j))
  exact nonzero_gram ι inj a sp (he.symm ▸ hli) T sep

#print axioms short_dual
end Coleman
end

noncomputable section
namespace Coleman
open Module UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.UniformPoints.PointBounds TraceTest

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module ℚ X]
variable (e : R →+ X) (h : R → ℕ)

def ball (b : ℕ) := e '' {x | h x ≤ b}
def small (b : ℕ) := Submodule.span ℚ (ball e h b)

/-- Local geometric input for one proper multiplicatively closed span.
The 16 maps insert the individual blocks of the fourth power. The energy
budget is the squared norm of the integral numerator of the transport. -/
inductive Quotients (e : R →+ X) (h : R → ℕ) (radius energy : ℕ) : Prop where
  | build (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K) (N σ : ℕ)
    (data : AffineData K N σ) (p : ℕ) (_ : Fact p.Prime)
    (V J I W : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
    (_ : Fintype J) (_ : DecidableEq J) (_ : AddCommGroup W) (_ : Module ℝ W)
    (E : Submodule (ZMod p) (Module.End (ZMod p) V)) (_ : FiniteDimensional (ZMod p) E)
    (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)
    (b : J → Module.End (ZMod p) V) (φ : I → V →ₗ[ZMod p] ZMod p)
    (adj : Module.End (ZMod p) V → Module.End (ZMod p) V)
    (ambient base : AddSubgroup W) (red : W → Quad V) (B : LinearMap.BilinForm ℝ W)
    (m : ℕ) (den r q : ℤ) (test : I → V → Module.End ℝ W)
    (L : Module.End (ZMod p) V → ZMod p → Set W)
    (point : Module.End (ZMod p) V → (ZMod p)ˣ → Fin N → K)
    (block : Fin 16 → X →+ Module.End ℝ W)
    (scale : (∀ k (t : ℚ) y, block k (t • y) = (t : ℝ) • block k y))
    (large : ack 23 (σ + 1) < p - 1)
    (proper : Fintype.card J < Module.finrank (ZMod p) E)
    (sep : (∀ y, (∀ i, φ i y = 0) → y = 0))
    (unit : (1 : Module.End (ZMod p) V) ∈ Submodule.span (ZMod p) (Set.range b))
    (good : (gram τ b).det ≠ 0)
    (adjOrth : (∀ f ∈ E, (∀ i, τ (f * b i) = 0) → ∀ i, τ (adj f * b i) = 0))
    (positive : (∀ x : W, x ≠ 0 → 0 < B x x))
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : (∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite))
    (hm : 2 < m)
    (bezout : r * den + q * (m : ℤ) = 1)
    (surj : (∀ z, ∃ x ∈ ambient, red x = z))
    (zero : (∀ x ∈ base, x ∈ ambient ∧ red x = 0))
    (stable : (∀ i v x, x ∈ ambient → test i v x ∈ ambient))
    (compatible : (∀ i v x, x ∈ ambient → red (test i v x) = checkVec τ b φ i v (red x)))
    (comm : (∀ i v k x, h x ≤ radius → test i v * block k (e x) = block k (e x) * test i v))
    (model : (∀ f ∈ E, ∀ t x, x ∈ L f t ↔ x ∈ ambient ∧ red x ∈ lagrangian f (adj f) t))
    (rational : (∀ f ∈ E, ∀ t, point f t ∈ points (data.field : Set K) data.X))
    (transport : ∀ f ∈ E, ∀ s t, point f s = point f t →
      ∃ u : Module.End ℝ W, (∃ a : Fin 16 → R, (∑ k, h (a k)) ≤ energy ∧
        (p : ℝ) • u = ∑ k, block k (e (a k))) ∧
        (∀ x, u x ∈ L f t ↔ x ∈ L f s) ∧
        (∀ x y, B (u x) (u y) = B x y) ∧
        ∀ x ∈ ambient, ∃ y ∈ base, den • (u x - x) = (m : ℤ) • y) :
    Quotients e h radius energy

theorem new_block (input : Count) {radius energy : ℕ} (d : Quotients e h radius energy) :
    ∃ y ∈ ball e h energy, y ∉ small e h radius := by
  obtain ⟨K,field,algClosed,charZero,N,σ,data,p,prime,V,J,I,W,addV,modV,fint,dec,addW,modW,
    E,fd,τ,b,φ,adj,ambient,base,red,B,m,den,r,q,test,L,point,block,
    scale,large,proper,sep,unit,good,adjOrth,positive,spans,finite,hm,bezout,surj,zero,stable,
    compatible,comm,model,rational,transport⟩ := d
  obtain ⟨_,_,_,_,_,_,_,_,u,⟨a,ha,hu⟩,failure⟩ :=
    trace_collision input data large E proper τ b φ sep unit good adj adjOrth
      ambient base red B positive spans finite m hm den r q bezout surj zero
      (fun i v => test i v) stable compatible L model point rational
      (fun _ _ _ u => ∃ a : Fin 16 → R, (∑ k, h (a k)) ≤ energy ∧
        (p : ℝ) • u = ∑ k, block k (e (a k))) transport
  by_contra! all
  apply failure
  intro i v x
  have each (k : Fin 16) (y : X) (hy : y ∈ small e h radius) :
      test i v * block k y = block k y * test i v := by
    unfold small at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,hw,rfl⟩ := hz
      exact comm i v k w hw
    | zero => simp
    | add y z _ _ hy hz => rw [map_add,mul_add,add_mul,hy,hz]
    | smul t y _ hy => rw [scale, mul_smul_comm, smul_mul_assoc, hy]
  have inside (k : Fin 16) : e (a k) ∈ small e h radius := by
    have hk : h (a k) ≤ ∑ j, h (a j) :=
      Finset.single_le_sum (f := fun j => h (a j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    exact all _ ⟨a k, hk.trans ha, rfl⟩
  have hu' : test i v * u = u * test i v := by
    have np : (p : ℝ) ≠ 0 := by exact_mod_cast prime.out.ne_zero
    apply smul_right_injective _ np
    change (p : ℝ) • (test i v * u) = (p : ℝ) • (u * test i v)
    rw [← mul_smul_comm, ← smul_mul_assoc (p : ℝ) u, hu, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => each k _ (inside k)
  exact DFunLike.congr_fun hu' x

/-- These three parameters are shared over all varieties in the family.
The argument uses squared norms throughout. The initial allowance ensures
the identity always lies in the ball. -/
structure Budget where
  rank : ℕ
  start : ℕ
  energy : ℕ → ℕ

def Budget.step (P : Budget) (n : ℕ) :=
  max n (max ((P.start+n)^2) (P.energy (P.start+n)))
def Budget.last (P : Budget) := P.start + P.step^[P.rank] 0
def Budget.D (P : Budget) := denominator P.rank P.last
theorem Budget.pos (P : Budget) : 0 < P.D := Nat.factorial_pos _

def LocalModels (P : Budget) : Prop :=
  ∀ b, P.start ≤ b → small e h b ≠ ⊤ →
    (∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b) →
    Quotients e h b (P.energy b)

variable [FiniteDimensional ℚ X]

theorem full_ball (input : Count) (P : Budget) (dim : finrank ℚ X ≤ P.rank)
    (submul : ∀ x y, h (x*y) ≤ h x * h y) (models : LocalModels e h P) :
    small e h P.last = ⊤ := by
  let F := fun n => ball e h (P.start+n)
  have mono : Monotone F := by
    intro i j hij x hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨z,le_trans hz (Nat.add_le_add_left hij _),rfl⟩
  apply grow_span F mono P.step (fun n => le_max_left _ _) _ 0 P.rank dim
  intro n hn
  let b := P.start + n
  have bound : max (b^2) (P.energy b) ≤ P.start + P.step n :=
    le_trans (le_max_right _ _) (Nat.le_add_left _ _)
  by_cases closed : ∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b
  · obtain ⟨_,⟨x,hx,rfl⟩,outside⟩ :=
      new_block e h input (models b (Nat.le_add_right _ _) hn closed)
    exact ⟨_,⟨x,le_trans hx (le_trans (le_max_right _ _) bound),rfl⟩,outside⟩
  · push Not at closed
    obtain ⟨x,y,hx,hy,ho⟩ := closed
    have le : h (x*y) ≤ b^2 := by rw [sq]; exact le_trans (submul x y) (Nat.mul_le_mul hx hy)
    exact ⟨_,⟨x*y,le_trans le (le_trans (le_max_left _ _) bound),rfl⟩,ho⟩

/-- Data for a principally polarized object. X is its rational endomorphism
space, h the squared Rosati norm, and T its integral homology trace. -/
def Principal (P : Budget) (T : R →+ ℤ) : Prop :=
  Separates T ∧ ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℚ Y)
    (_ : FiniteDimensional ℚ Y) (j : R →+ Y) (norm : R → ℕ),
    Function.Injective j ∧ finrank ℚ Y ≤ P.rank ∧
    (∀ x y, norm (x*y) ≤ norm x * norm y) ∧
    (∀ b x y, norm x ≤ b → norm y ≤ b → |T (x*y)| ≤ (b : ℤ)) ∧
    LocalModels j norm P

theorem Principal.dual (input : Count) {P : Budget} {T : R →+ ℤ}
    (d : Principal P T) : DualBound T P.D := by
  obtain ⟨sep,Y,addY,modY,fin,j,norm,inj,dim,submul,cs,models⟩ := d
  exact short_dual j inj T sep {x | norm x ≤ P.last} P.rank P.last dim
    (fun x hx y hy => cs _ x y hx hy) (full_ball j norm input P dim submul models)

#print axioms new_block
#print axioms full_ball
#print axioms Principal.dual
end Coleman
end

noncomputable section
open CategoryTheory AlgebraicGeometry MonObj GrpObj
namespace Coleman

structure AV (K : Type) [Field K] where
  G : Grp (Over (Spec (.of K)))
  proper : IsProper G.X.hom
  integral : GeometricallyIntegral G.X.hom

attribute [instance] AV.proper AV.integral

namespace AV
variable {K : Type} [Field K] (A B : AV K)
instance comm : IsCommMonObj A.G.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.G.X

def dim : ℕ := ((topologicalKrullDim A.G.X.left).unbotD 0).toNat

abbrev base (K : Type) [Field K] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

abbrev Points := Additive (base K ⟶ A.G.X)
/-- Algebraic group homomorphisms, written additively. -/
def Hom := Additive (A.G ⟶ B.G)
instance : AddCommGroup (A.Hom B) := inferInstanceAs (AddCommGroup (Additive (A.G ⟶ B.G)))

variable {A B} {C : AV K}
def raw (f : A.Hom B) : A.G ⟶ B.G := Additive.toMul f
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C := Additive.ofMul (raw f ≫ raw g)
def ident (A : AV K) : A.Hom A := Additive.ofMul (𝟙 A.G)

theorem raw_inj : Function.Injective (raw (A := A) (B := B)) := fun _ _ h =>
  congrArg (fun f : A.G ⟶ B.G => Additive.ofMul f) h

theorem comp_add (f : B.Hom C) (g h : A.Hom B) :
    comp f (g+h) = comp f g + comp f h :=
  raw_inj (MonObj.mul_comp (raw g) (raw h) (raw f))
theorem add_comp (f g : B.Hom C) (h : A.Hom B) :
    comp (f+g) h = comp f h + comp g h :=
  raw_inj (MonObj.comp_mul (raw h) (raw f) (raw g))
theorem comp_zero (f : B.Hom C) : comp f (0 : A.Hom B) = 0 :=
  raw_inj (MonObj.one_comp (raw f))
theorem zero_comp (f : A.Hom B) : comp (0 : B.Hom C) f = 0 :=
  raw_inj (MonObj.comp_one (raw f))

abbrev EndRing (A : AV K) := A.Hom A
instance endRing (A : AV K) : Ring A.EndRing where
  mul := comp
  one := ident A
  zero_mul := zero_comp
  mul_zero := comp_zero
  one_mul f := raw_inj (Category.comp_id (raw f))
  mul_one f := raw_inj (Category.id_comp (raw f))
  mul_assoc f g h := raw_inj (Category.assoc (raw h) (raw g) (raw f)).symm
  left_distrib := comp_add
  right_distrib := add_comp

def pts (f : A.Hom B) : A.Points →+ B.Points where
  toFun x := Additive.ofMul (Additive.toMul x ≫ (raw f).hom.hom)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (raw f).hom.hom)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp
    (Additive.toMul x) (Additive.toMul y) (raw f).hom.hom)

@[simp] theorem pts_comp (g : B.Hom C) (f : A.Hom B) (x : A.Points) :
    pts (comp g f) x = pts g (pts f x) :=
  congrArg Additive.ofMul (Category.assoc (Additive.toMul x) (raw f).hom.hom (raw g).hom.hom).symm

def evaluate (x : A.Points) : A.Hom B →+ B.Points where
  toFun f := pts f x
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (Additive.toMul x))
  map_add' f g := congrArg Additive.ofMul (MonObj.comp_mul
    (Additive.toMul x) (raw f).hom.hom (raw g).hom.hom)

@[simp] theorem pts_neg (f : A.Hom B) (x : A.Points) : pts (-f) x = -pts f x :=
  map_neg (evaluate x) f
@[simp] theorem pts_nsmul (n : ℕ) (f : A.Hom B) (x : A.Points) :
    pts (n • f) x = n • pts f x := map_nsmul (evaluate x) n f
@[simp] theorem pts_zsmul (n : ℤ) (f : A.Hom B) (x : A.Points) :
    pts (n • f) x = n • pts f x := map_zsmul (evaluate x) n f

def torsion (A : AV K) (n : ℕ) : AddSubgroup A.Points where
  carrier := {x | n • x = 0}
  add_mem' {x y} hx hy := by
    change n • x = 0 at hx
    change n • y = 0 at hy
    change n • (x + y) = 0
    rw [smul_add,hx,hy,add_zero]
  zero_mem' := smul_zero n
  neg_mem' {x} hx := by
    change n • x = 0 at hx
    change n • (-x) = 0
    rw [smul_neg,hx,neg_zero]

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def sourceMap (s : Gal K) : base K ⟶ base K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (s : AlgebraicClosure K →+* AlgebraicClosure K))) (by
    simp only [base, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes))

def action (A : AV K) (s : Gal K) : A.Points →+ A.Points where
  toFun P := Additive.ofMul (sourceMap s ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (sourceMap s))
  map_add' x y := congrArg Additive.ofMul
    (MonObj.comp_mul (sourceMap s) (Additive.toMul x) (Additive.toMul y))

variable {n : ℕ}

def act (s : Gal K) (x : A.torsion n) : A.torsion n :=
  ⟨action A s x.val, show n • action A s x.val = 0 from
    (map_nsmul (action A s) n x.val).symm.trans
      ((congrArg (action A s) (show n • x.val = 0 from x.property)).trans (map_zero _))⟩

def Equivariant (f : A.torsion n →+ B.torsion n) : Prop :=
  ∀ (s : Gal K) x, f (act s x) = act s (f x)

def restrict (n : ℕ) (f : A.Hom B) : A.torsion n →+ B.torsion n :=
  ((pts f).comp (A.torsion n).subtype).codRestrict _ fun x =>
    show n • pts f x.val = 0 from (map_nsmul (pts f) n x.val).symm.trans
      ((congrArg (pts f) (show n • x.val = 0 from x.property)).trans (map_zero _))

theorem restrict_equivariant (n : ℕ) (f : A.Hom B) : Equivariant (restrict n f) :=
  fun s x => Subtype.ext (congrArg Additive.ofMul
    (Category.assoc (sourceMap s) (Additive.toMul x.val) (raw f).hom.hom))

def IsIsogeny (u : A.Hom B) : Prop :=
  Function.Surjective (pts u) ∧ Set.Finite {x | pts u x = 0}

#print axioms restrict_equivariant
end AV
end Coleman
end

noncomputable section
namespace Coleman.AV
open scoped CategoryTheory.MonObj
open UniformBombieriLang.UniformPoints.PointBounds

variable {K : Type} [Field K] {A B : AV K} {n : ℕ}

abbrev Rect (d e : ℕ) := Matrix (Fin d) (Fin e) ℤ

def tr (d : ℕ) : Rect d d →+ ℤ where
  toFun M := ∑ i, M i i
  map_zero' := by simp
  map_add' M N := by simp [Finset.sum_add_distrib]

theorem matrix_basis {R : Type} [Ring R] {d : ℕ} (ρ : R →+ Rect d d)
    (inj : Function.Injective ρ) : ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ R) := by
  let f := ρ.toIntLinearMap
  let _ : Module.Finite ℤ R := Module.Finite.of_injective f inj
  let _ : Module.IsTorsionFree ℤ R := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro c x h
    have hz : c • f x = 0 := by rw [← map_smul, h, map_zero]
    exact (smul_eq_zero.mp hz).imp_right (fun h' => inj (h'.trans (map_zero f).symm)))
  exact ⟨_,⟨Module.finBasis ℤ R⟩⟩

theorem faithful_trace {R : Type} [Ring R] {d : ℕ} (ρ : R →+* Rect d d)
    (sep : Separates ((tr _).comp ρ.toAddMonoidHom)) : Function.Injective ρ := by
  intro x y eq
  apply sub_eq_zero.mp
  apply sep
  intro w
  change tr _ (ρ ((x-y)*w)) = 0
  rw [map_mul ρ,map_sub ρ,eq,sub_self,zero_mul,map_zero]

/-- The universal property of multiplication by m, on geometric torsion. -/
def Factors (A B : AV K) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ w : A.Hom B, (∀ x : A.torsion m, pts w x.val = 0) →
    ∃ z : A.Hom B, w = m • z

/-- A graph quotient with an extra copy of B, inside a principally
polarized product. The graph inclusion k is injective on points. -/
def GraphModel (P : Budget) (f : A.torsion n →+ B.torsion n) : Prop :=
  ∃ (Z : AV K) (a : A.Hom Z) (k j : B.Hom Z) (l : Z.Hom B)
    (ρ : Z.EndRing →+* Rect (2*Z.dim) (2*Z.dim)),
    Principal P ((tr _).comp ρ.toAddMonoidHom) ∧ Factors Z Z ∧
    (∀ x, pts l (pts j x) = x) ∧
    (∀ x : A.torsion n, pts a x.val + pts k (f x).val = 0) ∧
    Function.Injective (pts k)

theorem graph_tate (input : Count) {P : Budget} {f : A.torsion n →+ B.torsion n}
    (g : GraphModel P f) : ∃ u : A.Hom B, ∀ x : A.torsion n, pts u x.val = P.D • (f x).val := by
  obtain ⟨Z,a,k,j,l,ρ,pr,factor,lj,graph,inj⟩ := g
  obtain ⟨r,⟨basis⟩⟩ := matrix_basis ρ.toAddMonoidHom (faithful_trace ρ pr.1)
  have div (m : ℕ) (hm : 0 < m) (x y : Z.EndRing) (eq : comp k l * x = m • y) :
      ∃ z, comp j l * x = m • z := by
    apply factor m hm
    intro t
    have he := congrArg (fun w : Z.EndRing => pts w t.val) eq
    change pts (comp (comp k l) x) t.val = pts (m • y) t.val at he
    have ht : m • t.val = 0 := t.property
    rw [pts_comp,pts_comp,pts_nsmul,← map_nsmul,ht,map_zero] at he
    have hz := inj (he.trans (map_zero (pts k)).symm)
    change pts (comp (comp j l) x) t.val = 0
    rw [pts_comp,pts_comp,hz,map_zero]
  obtain ⟨w,hw⟩ := (Principal.dual input pr).divide pr.1 basis (comp k l) (comp j l) div
  have ret (y : B.Points) : pts l (pts w (pts k y)) = P.D • y := by
    have he := congrArg (fun v : Z.EndRing => pts v (pts j y)) hw
    change pts (comp w (comp k l)) (pts j y) = pts (P.D • comp j l) (pts j y) at he
    simp only [pts_comp,pts_nsmul,lj] at he
    rw [he,map_nsmul,lj]
  refine ⟨-(comp l (comp w a)), fun x => ?_⟩
  rw [pts_neg, pts_comp, pts_comp, ← ret, neg_eq_iff_add_eq_zero, ← map_add, ← map_add,
    graph x, map_zero,map_zero]

theorem coprime_lift {D : ℕ} (cop : D.Coprime n)
    {f : A.torsion n →+ B.torsion n} (u : A.Hom B)
    (lift : ∀ x : A.torsion n, pts u x.val = D • (f x).val) :
    ∃ v : A.Hom B, restrict n v = f := by
  have bez : IsCoprime (D : ℤ) (n : ℤ) := cop.isCoprime
  obtain ⟨r,s,hrs⟩ := bez
  refine ⟨r • u, AddMonoidHom.ext fun x => Subtype.ext ?_⟩
  change pts (r • u) x.val = (f x).val
  have hz : n • (f x).val = 0 := (f x).property
  have he := congrArg (fun i : ℤ => i • (f x).val) hrs
  rw [pts_zsmul,lift]
  simpa only [add_smul,mul_smul,natCast_zsmul,hz,smul_zero,add_zero,one_smul] using he

/-- Only finiteness of n-torsion and surjectivity of multiplication
are needed. No cardinality, dimension or kernel criterion is required. -/
structure Multiplication (A : AV K) : Prop where
  finite (m : ℕ) (hm : 0 < m) : Set.Finite {x : A.Points | m • x = 0}
  onto (m : ℕ) (hm : 0 < m) : Function.Surjective (fun x : A.Points => m • x)

theorem pts_one (x : A.Points) : pts (1 : A.EndRing) x = x :=
  congrArg Additive.ofMul (CategoryTheory.Category.comp_id (Additive.toMul x))

/-- A scalar on torsion, nonzero modulo n, implies an inverse up to a
positive integer. The integer itself need not be bounded. -/
theorem scalar_isogeny {d r : ℕ} (b : Module.Basis (Fin r) ℤ A.EndRing)
    (fac : Factors A A) (a : Multiplication A)
    (hn : 0 < n) (hd : ¬ n ∣ d) (x : A.EndRing)
    (eq : ∀ t : A.torsion n, pts x t.val = d • t.val) :
    IsIsogeny x := by
  obtain ⟨y,hy⟩ := fac n hn (x - d • (1 : A.EndRing)) (by
    intro t
    have h : pts (x - d • (1 : A.EndRing)) t.val =
        pts x t.val - pts (d • (1 : A.EndRing)) t.val := map_sub (evaluate t.val) _ _
    rw [h,pts_nsmul,pts_one,eq t,sub_self])
  obtain ⟨m,v,hm,forward,back⟩ := scaled_inverse b x (scalar_regular b hn hd x y hy)
  constructor
  · intro z
    obtain ⟨w,hw⟩ := a.onto m hm z
    refine ⟨pts v w,?_⟩
    have h := congrArg (fun u : A.EndRing => pts u w) forward
    change pts (comp x v) w = pts (m • (1 : A.EndRing)) w at h
    rw [pts_comp,pts_nsmul,pts_one] at h
    exact h.trans hw
  · apply (a.finite m hm).subset
    intro z hz
    change pts x z = 0 at hz
    have h := congrArg (fun u : A.EndRing => pts u z) back
    change pts (comp v x) z = pts (m • (1 : A.EndRing)) z at h
    rw [pts_comp,hz,map_zero,pts_nsmul,pts_one] at h
    exact h.symm

theorem composite_scalar {D : ℕ} (f : A.torsion n ≃+ B.torsion n) (u : A.Hom B)
    (v : B.Hom A) (hu : ∀ x : A.torsion n, pts u x.val = D • (f x).val)
    (hv : ∀ y : B.torsion n, pts v y.val = D • (f.symm y).val) :
    ∀ x : A.torsion n, pts (comp v u) x.val = (D*D) • x.val := by
  intro x
  rw [pts_comp,hu x,map_nsmul,hv (f x),f.symm_apply_apply,mul_smul]

theorem inverse_equivariant (f : A.torsion n ≃+ B.torsion n) (hf : Equivariant f.toAddMonoidHom) :
    Equivariant f.symm.toAddMonoidHom := by
  intro s y
  apply f.injective
  change f (f.symm (act s y)) = f (act s (f.symm y))
  have h : f (act s (f.symm y)) = act s (f (f.symm y)) := hf s (f.symm y)
  rw [h,f.apply_symm_apply,f.apply_symm_apply]

#print axioms graph_tate
#print axioms coprime_lift
#print axioms scalar_isogeny
#print axioms composite_scalar
end Coleman.AV
end

noncomputable section
namespace Coleman.AV
open scoped CategoryTheory.MonObj
open UniformBombieriLang.UniformPoints.PointBounds Module

variable {K : Type} [Field K] {A B Z : AV K} {d g : ℕ}

def sandwich (l : Z.Hom A) (j : A.Hom Z) : Z.EndRing →+ A.EndRing where
  toFun w := comp l (comp w j)
  map_zero' := by rw [zero_comp,comp_zero]
  map_add' := by intro w v; rw [add_comp,comp_add]

theorem tr_flip {d e : ℕ} (M : Rect d e) (N : Rect e d) :
    tr d (M*N) = tr e (N*M) := by
  change ∑ i, (M*N) i i = ∑ j, (N*M) j j
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

abbrev Realization (A : AV K) := A.EndRing →+* Rect (2*A.dim) (2*A.dim)
def traceOf (ρ : Realization A) := (tr _).comp ρ.toAddMonoidHom

def ProductModel (P : Budget) (ρ : Realization A) : Prop :=
  Function.Injective ρ ∧ ∃ (Z : AV K) (l : Z.Hom A) (j : A.Hom Z) (τ : Realization Z)
    (L : Rect (2*A.dim) (2*Z.dim)) (J : Rect (2*Z.dim) (2*A.dim)),
    Principal P (traceOf τ) ∧ L * J = 1 ∧
    (∀ w, ρ (sandwich l j w) = L * τ w * J) ∧
    (∀ x, τ (sandwich j l x) = J * ρ x * L)

theorem product_dual (input : Count) {P : Budget} {ρ : Realization A}
    (model : ProductModel P ρ) : DualBound (traceOf ρ) P.D := by
  obtain ⟨inj,Z,l,j,τ,L,J,pr,lj,left,right⟩ := model
  apply (Principal.dual input pr).corner _ (sandwich l j) (sandwich j l)
  · intro x
    apply inj
    rw [left,right,← Matrix.mul_assoc,← Matrix.mul_assoc,lj,Matrix.one_mul,
      Matrix.mul_assoc,lj,Matrix.mul_one]
  · intro w x
    change tr _ (τ (w * sandwich j l x)) = tr _ (ρ (sandwich l j w * x))
    rw [map_mul τ,map_mul ρ,right,left,← Matrix.mul_assoc, tr_flip _ L]
    simp only [Matrix.mul_assoc]

abbrev Homology := ∀ (K : Type) [Field K] [NumberField K] (A : AV K), Realization A

/-- Pairwise geometry only. No uniform Tate or discriminant conclusion is an input. -/
def Geometry (H : Homology) (g d : ℕ) (P : Budget) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
    ∀ (A B : AV K), A.dim ≤ g → B.dim ≤ g →
    (Multiplication A ∧ Factors A B) ∧
    (∀ n, 0 < n → ∀ f : A.torsion n →+ B.torsion n, Equivariant f → GraphModel P f) ∧
    ∃ r : ℕ, r ≤ P.rank ∧
      Nonempty (Basis (Fin r) ℤ A.EndRing) ∧ ProductModel P (H K A)

def TateAt (D n : ℕ) (A B : AV K) : Prop :=
  (∀ u : A.Hom B, restrict n u = 0 ↔ ∃ v : A.Hom B, u = n • v) ∧
  ∀ f : A.torsion n →+ B.torsion n, Equivariant f →
    (∃ u : A.Hom B, restrict n u = D • f) ∧
    (D.Coprime n → ∃ u : A.Hom B, restrict n u = f) ∧
    (¬n ∣ D → Function.Bijective f → ∃ u : A.Hom B, IsIsogeny u)

theorem tate_at (input : Count) (P : Budget)
    (fac : Factors A B) (aa : Factors A A) (bb : Factors B B)
    (a : Multiplication A) (b : Multiplication B)
    {r s : ℕ} (ba : Basis (Fin r) ℤ A.EndRing) (bb' : Basis (Fin s) ℤ B.EndRing)
    {n : ℕ} (hn : 0 < n)
    (models : ∀ f : A.torsion n →+ B.torsion n, Equivariant f → GraphModel P f)
    (reverse : ∀ f : B.torsion n →+ A.torsion n, Equivariant f → GraphModel P f) :
    TateAt (P.D * P.D) n A B := by
  constructor
  · intro u
    constructor
    · intro hu
      exact fac n hn u fun x => congrArg (fun f : A.torsion n →+ B.torsion n =>
        (f x).val) hu
    · rintro ⟨v,rfl⟩
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      change pts (n • v) x.val = 0
      rw [pts_nsmul,← map_nsmul,show n • x.val = 0 from x.property,map_zero]
  · intro f hf
    obtain ⟨u,hu⟩ := graph_tate input (models f hf)
    have twice (x : A.torsion n) : pts (P.D • u) x.val = (P.D * P.D) • (f x).val := by
      rw [pts_nsmul,hu x,mul_smul]
    refine ⟨⟨P.D • u,?_⟩,fun cop => coprime_lift cop _ twice,?_⟩
    · apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      rw [AddMonoidHom.smul_apply]
      exact twice x
    · intro large bij
      let e := AddEquiv.ofBijective f bij
      obtain ⟨v,hv⟩ := graph_tate input (reverse _ (inverse_equivariant e hf))
      have left := scalar_isogeny ba aa a hn large (comp v u) (composite_scalar e u v hu hv)
      have right := scalar_isogeny bb' bb b hn large (comp u v) (composite_scalar e.symm v u hv hu)
      refine ⟨u,?_,left.2.subset ?_⟩
      · intro z
        obtain ⟨y,hy⟩ := right.1 z
        exact ⟨pts v y,(pts_comp u v y).symm.trans hy⟩
      · intro z hz
        change pts u z = 0 at hz
        change pts (comp v u) z = 0
        rw [pts_comp,hz,map_zero]

/-- A single integer works for all fields, pairs and torsion levels. The
discriminant bound is independent of the integral basis. -/
theorem transfer (H : Homology) (input : Count) (geometry : ∃ P, Geometry H g d P) :
    ∃ D C : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ (A B : AV K), A.dim ≤ g → B.dim ≤ g →
      (∀ n, 0 < n → TateAt D n A B) ∧
      ∃ r : ℕ, Function.Injective (H K A) ∧ Nonempty (Basis (Fin r) ℤ A.EndRing) ∧
      ∀ a : Basis (Fin r) ℤ A.EndRing,
        let Δ := (traceMatrix (traceOf (H K A)) a).det.natAbs
        0 < Δ ∧ Δ ≤ C := by
  obtain ⟨P,models⟩ := geometry
  refine ⟨P.D * P.D, P.D ^ P.rank, Nat.mul_pos P.pos P.pos, ?_⟩
  intro K _ _ degree A B ha hb
  obtain ⟨basic,graphs,r,hr,basis,product⟩ := models K degree A B ha hb
  obtain ⟨basicB,rev,s,_,⟨b⟩,_⟩ := models K degree B A hb ha
  obtain ⟨a⟩ := basis
  have aa := (models K degree A A ha ha).1.2
  have bb := (models K degree B B hb hb).1.2
  refine ⟨fun n hn => tate_at input P basic.2 aa bb basic.1 basicB.1 a b hn (graphs n hn)
    (rev n hn),r,product.1,⟨a⟩,?_⟩
  intro a
  have h := (product_dual input product).discriminant a
  rw [Fintype.card_fin] at h
  have div := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_natCast] at div
  have hp := pow_pos P.pos r
  exact ⟨Nat.pos_of_dvd_of_pos div hp,
    (Nat.le_of_dvd hp div).trans (Nat.pow_le_pow_right P.pos hr)⟩

#print axioms product_dual
#print axioms tate_at
#print axioms transfer
end Coleman.AV
end

noncomputable section
namespace Coleman
open UniformBombieriLang.UniformPoints.PointBounds Module Matrix

/-- A frame of integral elements, allowed to be a basis only over ℚ. -/
structure Frame (R : Type*) [Ring R] (D B r : ℕ) where
  T : R →+ ℤ
  a : Fin r → R
  sep : Separates T
  divides : (traceMatrix T a).det ∣ (D : ℤ)
  pair : ∀ i j, |T (a i * a j)| ≤ (B : ℤ)
  triple : ∀ i j k, |T (a i * a j * a k)| ≤ (B : ℤ)
  detects : ∀ L : R →+ ℤ, (∀ i, L (a i) = 0) → ∀ x, L x = 0

def Budget.width (P : Budget) := P.last * P.last + P.last

variable {D B r : ℕ} {R S : Type*} [Ring R] [Ring S]

theorem Principal.frame (input : Count) {P : Budget} {T : R →+ ℤ}
    (d : Principal P T) :
    ∃ r ≤ P.rank, Nonempty (Frame R P.D P.width r) := by
  classical
  obtain ⟨sep,Y,addY,modY,fin,j,norm,inj,dim,submul,cs,models⟩ := d
  have full := full_ball j norm input P dim submul models
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent ℚ (ball j norm P.last)
  let _ : Fintype b := hli.set_finite_of_isNoetherian.fintype
  let r := Fintype.card b
  let e : Fin r ≃ b := (Fintype.equivFin b).symm
  choose a ha hea using (fun i : Fin r => hb (e i).property)
  have he : j ∘ a = (Subtype.val : b → Y) ∘ e := funext hea
  have sp : Submodule.span ℚ (Set.range (j ∘ a)) = ⊤ := by
    rw [he, e.surjective.range_comp, Subtype.range_coe, hspan]
    exact full
  have hi : LinearIndependent ℚ (j ∘ a) := by rw [he]; exact hli.comp e e.injective
  have hr : r ≤ P.rank := hli.fintype_card_le_finrank.trans dim
  have hshort (i) : norm (a i) ≤ P.last := ha i
  have hwide (i) : norm (a i) ≤ P.width := (hshort i).trans (Nat.le_add_left _ _)
  refine ⟨r,hr,⟨⟨T,a,sep,?_,fun i k => cs _ _ _ (hwide i) (hwide k),
    fun i k l => cs _ _ _ ?_ (hwide l),detect j inj a sp⟩⟩⟩
  · exact gram_dvd T a P.rank P.last (by rw [Fintype.card_fin]; exact hr)
      (fun i k => cs _ _ _ (hshort i) (hshort k)) (nonzero_gram j inj a sp hi T sep)
  · exact (submul _ _).trans
      ((Nat.mul_le_mul (hshort _) (hshort _)).trans (Nat.le_add_right _ _))

namespace Frame

variable (F : Frame R D B r) (G : Frame S D B r)

def coord (i : Fin r) : R →+ ℤ := F.T.comp (AddMonoidHom.mulRight (F.a i))

theorem ext (x y : R) (he : ∀ i, F.coord i x = F.coord i y) : x = y := by
  apply sub_eq_zero.mp
  apply F.sep
  apply F.detects (F.T.comp (AddMonoidHom.mulLeft (x-y)))
  intro i
  change F.T ((x-y) * F.a i) = 0
  rw [sub_mul,map_sub,sub_eq_zero]
  exact he i

/-- Integral interpolation in trace coordinates by Cramer's rule. -/
theorem cover (v : Fin r → ℤ) : ∃ x, ∀ i, F.coord i x = (D : ℤ) * v i := by
  obtain ⟨c,hc⟩ := F.divides
  let u := (traceMatrix F.T F.a).cramer v
  refine ⟨c • ∑ j, u j • F.a j, fun i => ?_⟩
  have hi := congrFun (Matrix.mulVec_cramer (traceMatrix F.T F.a) v) i
  simp only [mulVec, dotProduct, traceMatrix, of_apply, Pi.smul_apply, smul_eq_mul] at hi
  change F.T ((c • ∑ j, u j • F.a j) * F.a i) = _
  rw [smul_mul_assoc,map_zsmul,zsmul_eq_mul,Int.cast_id,hc,mul_comm (traceMatrix F.T F.a).det c, mul_assoc]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id]
  exact congrArg (c * ·) (by simpa only [u,traceMatrix,mul_comm] using hi)

def Box (B : ℕ) := {x : ℤ // |x| ≤ (B : ℤ)}

instance (B : ℕ) : Finite (Box B) := by
  let f : Box B → Fin (2*B+1) := fun x => ⟨(x.val + B).toNat, by
    have hx := abs_le.mp x.property
    omega⟩
  apply Finite.of_injective f
  intro x y h
  have hx := abs_le.mp x.property
  have hy := abs_le.mp y.property
  have he : (x.val + B).toNat = (y.val + B).toNat := congrArg Fin.val h
  apply Subtype.ext
  omega

abbrev Code (D B r : ℕ) :=
  (Fin r → Fin r → Box B) × (Fin r → Fin r → Fin r → Box B) × Set (Fin r → ZMod D)

def residue (x : R) : Fin r → ZMod D := fun i => F.coord i x

def code : Code D B r :=
  (fun i j => ⟨_, F.pair i j⟩,
   fun i j k => ⟨_, F.triple i j k⟩,
   Set.range F.residue)

theorem match_coords (same : F.code = G.code) (x : R) :
    ∃ y, ∀ i, G.coord i y = F.coord i x := by
  have hr : Set.range F.residue = Set.range G.residue :=
    congrArg (fun c : Code D B r => c.2.2) same
  have mem : F.residue x ∈ Set.range G.residue := by rw [← hr]; exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := mem
  choose v hv using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (G.coord i y) (F.coord i x) D).mp
    (congrFun hy i)
  obtain ⟨z,hz⟩ := G.cover v
  exact ⟨y+z, fun i => by rw [map_add,hz,← hv,add_sub_cancel]⟩

include G in
theorem compare (f g : R →+ S) (he : ∀ i, f (F.a i) = g (F.a i)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  apply G.ext
  intro j
  let L := (G.coord j).comp f - (G.coord j).comp g
  exact sub_eq_zero.mp (F.detects L (fun i => by simp [L, he]) x)

theorem equivalent (same : F.code = G.code) : Nonempty (R ≃+* S) := by
  choose f hf using F.match_coords G same
  have inj : Function.Injective f := by
    intro x y h
    exact F.ext x y fun i => by rw [← hf, ← hf, h]
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := G.match_coords F same.symm y
    exact ⟨x,G.ext _ _ fun i => (hf x i).trans (hx i)⟩
  let u : R →+ S := {
    toFun := f
    map_zero' := G.ext _ _ fun i => by rw [hf,map_zero,map_zero]
    map_add' := fun x y => G.ext _ _ fun i => by rw [hf,map_add,map_add,hf,hf] }
  have ua (i) : u (F.a i) = G.a i := by
    apply G.ext
    intro j
    refine (hf _ _).trans ?_
    exact congrArg (fun c : Code D B r => (c.1 i j).val) same
  have uprod (i j) : u (F.a i * F.a j) = G.a i * G.a j := by
    apply G.ext
    intro k
    refine (hf _ _).trans ?_
    exact congrArg (fun c : Code D B r => (c.2.1 i j k).val) same
  have umul (x y : R) : u (x*y) = u x * u y := by
    have first (i) : u (F.a i * y) = G.a i * u y := by
      have h := F.compare G (u.comp (AddMonoidHom.mulLeft (F.a i)))
        ((AddMonoidHom.mulLeft (G.a i)).comp u) (fun j => by
          change u (F.a i * F.a j) = G.a i * u (F.a j)
          rw [ua,uprod])
      exact DFunLike.congr_fun h y
    have h := F.compare G (u.comp (AddMonoidHom.mulRight y))
      ((AddMonoidHom.mulRight (u y)).comp u) (fun i => by
        change u (F.a i * y) = u (F.a i) * u y
        rw [ua,first])
    exact DFunLike.congr_fun h x
  exact ⟨{ Equiv.ofBijective f ⟨inj,surj⟩ with map_mul' := umul, map_add' := map_add u }⟩

#print axioms equivalent
end Frame
#print axioms Principal.frame
end Coleman
end

noncomputable section
namespace Coleman
open UniformBombieriLang.UniformPoints.PointBounds

structure RingType where
  carrier : Type
  [ring : Ring carrier]

attribute [instance] RingType.ring

def represented (s : Set RingType) (R : Type) [Ring R] : Prop :=
  ∃ O ∈ s, Nonempty (R ≃+* O.carrier)

/-- There are only finitely many integral rings with a frame of given
denominator, width, and rank. No classification of orders is used. -/
theorem finite_frames (D B r : ℕ) (hp : 0 < D) :
    ∃ s : Set RingType, s.Finite ∧ ∀ (R : Type) [Ring R],
    Frame R D B r → represented s R := by
  classical
  let _ : NeZero D := ⟨hp.ne'⟩
  let codes := {c : Frame.Code D B r | ∃ (O : RingType) (F : Frame O.carrier D B r), F.code = c}
  have fin : Finite (Frame.Code D B r) := by unfold Frame.Code; infer_instance
  choose O F he using fun c : codes => c.property
  refine ⟨Set.range O, Set.finite_range _, ?_⟩
  intro R _ H
  let c : codes := ⟨H.code,⟨⟨R⟩,H,rfl⟩⟩
  exact ⟨O c,⟨c,rfl⟩,H.equivalent (F c) (he c).symm⟩

theorem finite_principal (input : Count) (P : Budget) :
    ∃ s : Set RingType, s.Finite ∧ ∀ (R : Type) [Ring R] (T : R →+ ℤ),
    Principal P T → represented s R := by
  choose s hs cover using fun r => finite_frames P.D P.width r P.pos
  refine ⟨⋃ i : Fin (P.rank+1), s i.val, Set.finite_iUnion fun i => hs i.val, ?_⟩
  intro R _ T pr
  obtain ⟨r,hr,⟨F⟩⟩ := pr.frame input
  obtain ⟨O,ho,iso⟩ := cover r R F
  exact ⟨O, Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩,ho⟩,iso⟩

#print axioms finite_frames
#print axioms finite_principal
end Coleman

noncomputable section
namespace Coleman
open UniformBombieriLang.UniformPoints.PointBounds

/-- Arithmetic statement for arbitrary direct factors. For a
fixed order with faithful nondegenerate matrix trace, the idempotents
have finitely many orbits under ring automorphisms. -/
def IdempotentFiniteness : Prop :=
  ∀ (R : Type) [Ring R] (n : ℕ) (ρ : R →+* AV.Rect n n),
    Function.Injective ρ → Separates ((AV.tr n).comp ρ.toAddMonoidHom) →
    ∃ s : Set R, s.Finite ∧ ∀ e : R, e*e = e → ∃ σ : R ≃+* R, σ e ∈ s

open Module Matrix in
/-- Nondegeneracy makes the absolute determinant of the trace Gram matrix
a common denominator for all additive functionals. Apply the ideal proof. -/
theorem idempotent_finiteness : IdempotentFiniteness := by
  classical
  intro R _ n ρ inj sep
  obtain ⟨r,⟨a⟩⟩ := AV.matrix_basis ρ.toAddMonoidHom inj
  let _ : Module.Free ℤ R := Module.Free.of_basis a
  let _ : Module.Finite ℤ R := Module.Finite.of_basis a
  let T := (AV.tr n).comp ρ.toAddMonoidHom
  have nonzero : (traceMatrix T a).det ≠ 0 := by
    intro h
    obtain ⟨v,nv,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let w := ∑ i, v i • a i
    have row (j) : T (w * a j) = 0 := by
      have hj := congrFun hv j
      simp only [w, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul]
      simp only [zsmul_eq_mul, Int.cast_id]
      simpa only [mulVec, dotProduct, traceMatrix, of_apply, Pi.zero_apply, mul_comm] using hj
    have hw : w = 0 := by
      apply sep
      intro y
      change T (w * y) = 0
      rw [← a.sum_repr y]
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, row, smul_zero,
        Finset.sum_const_zero]
    exact nv (funext (Fintype.linearIndependent_iff.mp a.linearIndependent v hw))
  refine Orders.from_dual ρ sep (Int.natAbs_pos.mpr nonzero) ?_
  intro L
  exact trace_representative T L a a.span_eq _ (Int.dvd_natAbs.mpr (dvd_refl _))

#print axioms idempotent_finiteness

variable {R S U : Type} [Ring R] [Ring S] [Ring U]

def IsCorner (S : Type) [Ring S] (e : R) : Prop :=
  ∃ f : S →+ R, Function.Injective f ∧ (∀ x y, f (x*y) = f x * f y) ∧
    ∀ z, (∃ x, f x = z) ↔ e*z*e = z

theorem IsCorner.transport {e : R} (h : IsCorner S e) (σ : R ≃+* U) : IsCorner S (σ e) := by
  obtain ⟨f,inj,mul,im⟩ := h
  refine ⟨σ.toAddEquiv.toAddMonoidHom.comp f,σ.injective.comp inj,?_,?_⟩
  · intro x y
    change σ (f (x*y)) = σ (f x) * σ (f y)
    rw [mul,map_mul]
  · intro z
    obtain ⟨w,rfl⟩ := σ.surjective z
    change (∃ x, σ (f x) = σ w) ↔ σ e * σ w * σ e = σ w
    simp only [σ.injective.eq_iff,← map_mul σ,im]

theorem IsCorner.same {e : R} (h : IsCorner S e) (k : IsCorner U e) :
    Nonempty (S ≃+* U) := by
  obtain ⟨f,hf,mf,if'⟩ := h
  obtain ⟨g,hg,mg,ig⟩ := k
  choose u hu using fun x => (ig (f x)).mpr ((if' _).mp ⟨x,rfl⟩)
  have inj : Function.Injective u :=
    fun x y he => hf ((hu x).symm.trans ((congrArg g he).trans (hu y)))
  have surj : Function.Surjective u := by
    intro y
    obtain ⟨x,hx⟩ := (if' (g y)).mpr ((ig _).mp ⟨y,rfl⟩)
    exact ⟨x,hg ((hu x).trans hx)⟩
  refine ⟨{ Equiv.ofBijective u ⟨inj,surj⟩ with
    map_mul' := fun x y => hg ?_, map_add' := fun x y => hg ?_ }⟩
  · change g (u (x*y)) = g (u x * u y)
    rw [hu,mg,hu,hu,mf]
  · change g (u (x+y)) = g (u x + u y)
    rw [hu,map_add g,hu,hu,map_add f]

theorem finite_corners (R : Type) [Ring R] :
    ∃ t : Set RingType, t.Finite ∧ ∀ (n : ℕ) (ρ : R →+* AV.Rect n n),
      Function.Injective ρ → Separates ((AV.tr n).comp ρ.toAddMonoidHom) →
      ∀ (e : R), e*e=e → ∀ (S : Type) [Ring S], IsCorner S e → represented t S := by
  classical
  by_cases eligible : ∃ (n : ℕ) (ρ : R →+* AV.Rect n n), Function.Injective ρ ∧
      Separates ((AV.tr n).comp ρ.toAddMonoidHom)
  · obtain ⟨n,ρ,inj,sep⟩ := eligible
    obtain ⟨s,hs,orbits⟩ := idempotent_finiteness R n ρ inj sep
    let q := {e ∈ s | ∃ O : RingType, IsCorner O.carrier e}
    have fin : q.Finite := hs.subset fun _ he => he.1
    let _ := fin.fintype
    choose O hO using fun e : q => e.property.2
    refine ⟨Set.range O,Set.finite_range _,?_⟩
    intro _ _ _ _ e he S _ h
    obtain ⟨σ,hσ⟩ := orbits e he
    have h' := h.transport σ
    let a : q := ⟨σ e, hσ, ⟨S⟩, h'⟩
    exact ⟨O a,⟨a,rfl⟩,h'.same (hO a)⟩
  · exact ⟨∅,Set.finite_empty,fun n ρ inj sep => (eligible ⟨n,ρ,inj,sep⟩).elim⟩

namespace AV
variable {K : Type} [Field K] {A : AV K}

/-- Only a retraction into an object with principal data is needed for
Coleman. In particular, this input mentions neither torsion nor graph
quotients and makes no assertion about the trace on the retract. -/
def Covers (g d : ℕ) (P : Budget) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    ∀ A : AV K, A.dim ≤ g → ∃ (Z : AV K) (τ : Realization Z) (l : Z.Hom A) (j : A.Hom Z),
      comp l j = ident A ∧ Principal P (traceOf τ)

theorem Geometry.covers {H : Homology} {g d : ℕ} {P : Budget} (h : Geometry H g d P) :
    Covers g d P := by
  intro K _ _ degree A ha
  obtain ⟨_,_,_,_,_,inj,Z,l,j,τ,L,J,pr,lj,left,_⟩ := h K degree A A ha ha
  refine ⟨Z,τ,l,j,?_,pr⟩
  have eq : comp (1 : Z.EndRing) j = j := raw_inj (CategoryTheory.Category.comp_id (raw j))
  have r := left 1
  change H K A (comp l (comp (1 : Z.EndRing) j)) = _ at r
  rw [eq,map_one,Matrix.mul_one,lj] at r
  exact inj (r.trans (map_one _).symm)

theorem reassociate {B C D : AV K} (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    comp (comp h g) f = comp h (comp g f) :=
  raw_inj (CategoryTheory.Category.assoc (raw f) (raw g) (raw h)).symm

theorem retract_corner {Z : AV K} (l : Z.Hom A) (j : A.Hom Z)
    (lj : comp l j = ident A) :
    (comp j l) * (comp j l) = comp j l ∧ IsCorner A.EndRing (comp j l) := by
  have idl {B : AV K} (f : B.Hom A) : comp (ident A) f = f :=
    raw_inj (CategoryTheory.Category.comp_id (raw f))
  have idr {B : AV K} (f : A.Hom B) : comp f (ident A) = f :=
    raw_inj (CategoryTheory.Category.id_comp (raw f))
  have fix (x : A.EndRing) : sandwich l j (sandwich j l x) = x := by
    change comp l (comp (comp j (comp x l)) j) = x
    rw [reassociate,reassociate,lj,idr,← reassociate,lj,idl]
  have ret (w : Z.EndRing) : sandwich j l (sandwich l j w) = comp j l * w * comp j l := by
    change comp j (comp (comp l (comp w j)) l) = comp (comp (comp j l) w) (comp j l)
    simp only [reassociate]
  refine ⟨?_,sandwich j l,Function.LeftInverse.injective fix,?_,?_⟩
  · change comp (comp j l) (comp j l) = _
    rw [reassociate,← reassociate l j,lj,idl]
  · intro x y
    change comp j (comp (comp x y) l) = comp (comp j (comp x l)) (comp j (comp y l))
    simp only [reassociate]
    rw [← reassociate l j,lj,idl]
  · intro w
    constructor
    · rintro ⟨x,rfl⟩
      rw [← ret,fix]
    · exact fun eq => ⟨_, (ret w).trans eq⟩

#print axioms Geometry.covers
#print axioms retract_corner


open scoped CategoryTheory.MonObj

/-- Uniformity-free facts. Y is the quotient of the product by the graph,
with an extra B factor. Its pointwise kernel is prescribed on the two
axes, and j,l are the inclusion and projection of the extra B. -/
def QuotientLaw : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : AV K),
    Multiplication A ∧ Factors A B ∧
    ∀ n : ℕ, 0 < n → ∀ f : A.torsion n →+ B.torsion n, Equivariant f →
      ∃ (Y : AV K) (a : A.Hom Y) (k j : B.Hom Y) (l : Y.Hom B),
        Y.dim ≤ A.dim + 2 * B.dim ∧ comp l j = ident B ∧
        ∀ x y, pts a x + pts k y = 0 ↔ ∃ t : A.torsion n, t.val = x ∧ (f t).val = y

theorem Covers.basis {g d : ℕ} {P : Budget} (cov : Covers g d P)
    [NumberField K] (degree : Module.finrank ℚ K ≤ d) (ha : A.dim ≤ g) :
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ A.EndRing) := by
  obtain ⟨Z,τ,l,j,lj,pr⟩ := cov K degree A ha
  obtain ⟨_,u,inj,_,_⟩ := retract_corner l j lj
  exact matrix_basis (τ.toAddMonoidHom.comp u) ((faithful_trace τ pr.1).comp inj)

theorem Covers.graph {B : AV K} {g d n : ℕ} {P : Budget} (cov : Covers (3*g) d P)
    (law : QuotientLaw) [NumberField K] (degree : Module.finrank ℚ K ≤ d)
    (ha : A.dim ≤ g) (hb : B.dim ≤ g) (hn : 0 < n)
    (f : A.torsion n →+ B.torsion n) (hf : Equivariant f) : GraphModel P f := by
  obtain ⟨Y,a,k,j,l,dim,lj,ker⟩ := (law K A B).2.2 n hn f hf
  obtain ⟨Z,τ,p,i,pi,pr⟩ := cov K degree Y (by omega)
  have ret (z : Y.Points) : pts p (pts i z) = z := by
    rw [← pts_comp,pi]
    exact pts_one z
  refine ⟨Z,comp i a,comp i k,comp i j,comp l p,τ,pr,(law K Z Z).2.1,?_,?_,?_⟩
  · intro x
    rw [pts_comp,pts_comp,ret,← pts_comp,lj]
    exact pts_one x
  · intro x
    rw [pts_comp,pts_comp,← map_add,(ker _ _).mpr ⟨x,rfl,rfl⟩,map_zero]
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hz := congrArg (pts p) hy
    change pts p (pts (comp i k) y) = pts p 0 at hz
    rw [pts_comp,ret,map_zero] at hz
    obtain ⟨t,ht,ht'⟩ := (ker 0 y).mp (by rw [map_zero,hz,zero_add])
    have eq : t = 0 := Subtype.ext ht
    rw [← ht',eq,map_zero]
    rfl

/-- This version of the Tate theorem makes no hypothesis about uniform
trace discriminants, simultaneous choices of homology, or torsion sizes. -/
theorem uniform_tate (input : Count) (law : QuotientLaw) {g d : ℕ}
    (geo : ∃ P, Covers (3*g) d P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → TateAt D n A B := by
  obtain ⟨P,cov⟩ := geo
  refine ⟨_,Nat.mul_pos P.pos P.pos,?_⟩
  intro K _ _ degree A B ha hb n hn
  obtain ⟨_,⟨a⟩⟩ := cov.basis degree (A := A) (by omega)
  obtain ⟨_,⟨b⟩⟩ := cov.basis degree (A := B) (by omega)
  exact tate_at input P (law K A B).2.1 (law K A A).2.1 (law K B B).2.1
    (law K A B).1 (law K B A).1 a b hn (cov.graph law degree ha hb hn)
    (cov.graph law degree hb ha hn)

#print axioms Covers.graph
#print axioms uniform_tate

theorem coleman (input : Count)
    {g d : ℕ} (geo : ∃ P, Covers g d P) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ d → ∀ A : AV K, A.dim ≤ g → represented t A.EndRing := by
  obtain ⟨P,models⟩ := geo
  obtain ⟨s,hs,cover⟩ := finite_principal input P
  choose c hc useC using fun O : RingType => finite_corners O.carrier
  refine ⟨⋃ O ∈ s, c O,hs.biUnion (fun O _ => hc O),?_⟩
  intro K _ _ degree A ha
  obtain ⟨Z,τ,l,j,lj,pr⟩ := models K degree A ha
  let e := comp j l
  obtain ⟨idem,h⟩ := retract_corner l j lj
  have inj := faithful_trace τ pr.1
  obtain ⟨O,ho,⟨σ⟩⟩ := cover _ _ pr
  let π := τ.comp σ.symm.toRingHom
  have sep : Separates ((tr _).comp π.toAddMonoidHom) := by
    intro x hx
    apply σ.symm.injective
    rw [map_zero]
    apply pr.1
    intro y
    have ht := hx (σ y)
    change tr _ (τ (σ.symm (x * σ y))) = 0 at ht
    rw [map_mul σ.symm,σ.symm_apply_apply] at ht
    exact ht
  obtain ⟨U,hu,iso⟩ := useC O _ π (inj.comp σ.symm.injective) sep (σ e)
    (by rw [← map_mul σ,idem]) _ (h.transport σ)
  exact ⟨U,Set.mem_iUnion₂.mpr ⟨O,ho,hu⟩,iso⟩

#print axioms coleman
end AV
end Coleman

noncomputable section
namespace Coleman.AV
open CategoryTheory AlgebraicGeometry MonObj

variable {K : Type} [Field K]
def extendField {L : Type} [Field L] (A : AV K) (i : K →+* L) : AV L := by
  let f := Spec.map (CommRingCat.ofHom i)
  let G := (Over.pullback f).obj A.G.X
  let _ : GrpObj G := Functor.grpObjObj
  have p : IsProper G.hom := by dsimp [G]; infer_instance
  have hi : GeometricallyIntegral G.hom := by dsimp [G]; infer_instance
  exact ⟨⟨G⟩,p,hi⟩

def geometric (A : AV K) := A.extendField (algebraMap K (AlgebraicClosure K))

end Coleman.AV
end

noncomputable section
namespace Coleman
open Module

variable {R G : Type} [AddCommGroup R] [Group G] [Fintype G] {r : ℕ}
variable (b : Basis (Fin r) ℤ R) (ρ : G →* Module.End ℤ R)

def averaged (x y : R) : ℤ :=
  ∑ s : G, ∑ i, b.coord i (ρ s x) * b.coord i (ρ s y)

theorem averaged_invariant (t : G) (x y : R) :
    averaged b ρ (ρ t x) (ρ t y) = averaged b ρ x y := by
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro s
  rw [show Equiv.mulRight t s = s*t from rfl, map_mul ρ]
  rfl

theorem averaged_pos (x : R) (h : x ≠ 0) : 0 < averaged b ρ x x := by
  have someCoord : ∃ i, b.coord i x ≠ 0 := by
    by_contra! hz
    apply h
    apply b.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    exact hz i
  obtain ⟨i,hi⟩ := someCoord
  apply Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  refine ⟨1,Finset.mem_univ _,Finset.sum_pos' (fun j _ => mul_self_nonneg _) ?_⟩
  exact ⟨i,Finset.mem_univ _,by rw [map_one,one_apply_eq_self]; exact mul_self_pos.mpr hi⟩

theorem averaged_sub (x y z : R) :
    averaged b ρ (x-y) z = averaged b ρ x z - averaged b ρ y z := by
  simp only [averaged,map_sub,sub_mul, Finset.sum_sub_distrib]

theorem averaged_symm (x y : R) : averaged b ρ x y = averaged b ρ y x := by
  simp only [averaged,mul_comm]

theorem averaged_three (y z : R) : averaged b ρ ((3:ℤ) • y) z = 3 * averaged b ρ y z := by
  simp only [averaged,map_zsmul,zsmul_eq_mul,Int.cast_id,Finset.mul_sum,mul_assoc]

include b
/-- The shortest-moved-vector argument on a free integral lattice.
All metrics are constructed by summing over the finite action. -/
theorem trivial_level_three (t : G)
    (cong : ∀ x, ∃ y, ρ t x - x = (3 : ℤ) • y) : ∀ x, ρ t x = x := by
  classical
  intro w
  by_contra hw
  let P : ℕ → Prop := fun n => ∃ x, ρ t x ≠ x ∧ (averaged b ρ x x).toNat = n
  have ex : ∃ n, P n := ⟨_,w,hw,rfl⟩
  obtain ⟨x,hx,hmin⟩ := Nat.find_spec ex
  obtain ⟨y,hy⟩ := cong x
  have yp : 0 < averaged b ρ y y := averaged_pos b ρ y fun h => hx (sub_eq_zero.mp
    (by rw [hy,h,smul_zero]))
  have moved : ρ t y ≠ y := by
    intro fixed
    have he := averaged_invariant b ρ t x y
    rw [fixed] at he
    have eq := averaged_sub b ρ (ρ t x) x y
    rw [hy,averaged_three,he] at eq
    omega
  have lower := Nat.find_min' ex (show P (averaged b ρ y y).toNat from ⟨y,moved,rfl⟩)
  have nonneg : 0 ≤ averaged b ρ (ρ t x + x) (ρ t x + x) := by
    unfold averaged
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have par : averaged b ρ (ρ t x - x) (ρ t x - x) + averaged b ρ (ρ t x + x) (ρ t x + x) =
      2 * (averaged b ρ (ρ t x) (ρ t x) + averaged b ρ x x) := by
    simp only [averaged,← Finset.sum_add_distrib,Finset.mul_sum,map_add,map_sub]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hy,averaged_three,averaged_symm b ρ y,averaged_three,averaged_invariant] at par
  omega

def modThree (s : G) (i j : Fin r) : ZMod 3 := b.coord i (ρ s (b j))

theorem modThree_injective (faithful : Function.Injective ρ) :
    Function.Injective (modThree b ρ) := by
  intro s t hst
  have diff (j) : ∃ y, ρ s (b j) - ρ t (b j) = (3 : ℤ) • y := by
    choose v hv using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub
      (b.coord i (ρ t (b j))) (b.coord i (ρ s (b j))) 3).mp (congrFun (congrFun hst.symm i) j)
    refine ⟨∑ i, v i • b i, ?_⟩
    conv => lhs; rw [← b.sum_repr (ρ s (b j) - ρ t (b j))]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change b.coord i (ρ s (b j) - ρ t (b j)) • b i = _
    rw [map_sub,hv, mul_smul]
    rfl
  have cong (x : R) : ∃ y, ρ (t⁻¹*s) x - x = (3 : ℤ) • y := by
    choose v hv using diff
    have d : ρ s x - ρ t x = (3 : ℤ) • ∑ i, b.repr x i • v i := by
      conv => lhs; rw [← b.sum_repr x]
      rw [map_sum,map_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,map_smul,← smul_sub,hv,smul_comm]
    refine ⟨ρ t⁻¹ (∑ i, b.repr x i • v i),?_⟩
    have eq := congrArg (ρ t⁻¹) d
    rw [map_sub,← mul_apply_eq_comp,← map_mul ρ,← mul_apply_eq_comp (ρ t⁻¹) (ρ t),
        ← map_mul ρ,inv_mul_cancel,map_one,one_apply_eq_self,map_zsmul] at eq
    exact eq
  have eq : ρ (t⁻¹*s) = ρ 1 := by
    rw [map_one]
    exact LinearMap.ext (trivial_level_three b ρ _ cong)
  exact (inv_mul_eq_one.mp (faithful eq)).symm

theorem finite_action_bound (faithful : Function.Injective ρ) :
    Fintype.card G ≤ (3^r)^r := by
  have h := Fintype.card_le_of_injective _ (modThree_injective b ρ faithful)
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

#print axioms finite_action_bound
end Coleman

noncomputable section
namespace Coleman.AV
open Module UniformBombieriLang.UniformPoints.PointBounds

/-- The qualitative descent input. Take G to be the finite image on
geometric endomorphisms and L the field fixed by the kernel. Neither
the degree of L nor the size of G is assumed uniformly bounded. -/
def Descent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AV K),
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L)
      (G : Type) (_ : Group G) (_ : Fintype G)
      (α : G →* Module.End ℤ A.geometric.EndRing) (r : ℕ),
      Function.Injective α ∧ r ≤ 4*A.dim^2 ∧
      Nonempty (Basis (Fin r) ℤ A.geometric.EndRing) ∧
      finrank ℚ L ≤ finrank ℚ K * Fintype.card G ∧
      (A.extendField i).dim = A.dim ∧
      Nonempty (A.geometric.EndRing ≃+* (A.extendField i).EndRing)

def enlargedDegree (g d : ℕ) := d * (3 ^ (4*g^2)) ^ (4*g^2)

theorem geometric_coleman (input : Count)
    (descent : Descent) {g d : ℕ} (geo : ∃ P, Covers g (enlargedDegree g d) P) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A : AV K, A.dim ≤ g → represented t A.geometric.EndRing := by
  obtain ⟨t,ht,cover⟩ := coleman input geo
  refine ⟨t,ht,?_⟩
  intro K _ _ degree A ha
  obtain ⟨L,field,nf,i,G,group,fint,α,r,inj,hr,⟨b⟩,hl,dim,⟨e⟩⟩ := descent K A
  have rank := hr.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ha 2))
  have hG : Fintype.card G ≤ (3 ^ (4*g^2)) ^ (4*g^2) :=
    (finite_action_bound b α inj).trans
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) rank) r).trans
        (Nat.pow_le_pow_right (pow_pos (by decide : 0 < 3) _) rank))
  obtain ⟨O,ho,⟨f⟩⟩ := cover L (hl.trans (Nat.mul_le_mul degree hG))
    (A.extendField i) (dim.le.trans ha)
  exact ⟨O,ho,⟨e.trans f⟩⟩

#print axioms geometric_coleman
end Coleman.AV
end

noncomputable section
namespace Coleman.AV
open Module UniformBombieriLang.UniformPoints.PointBounds

/-- An explicit statement of the existence-of-a-cutoff consequence.
The same threshold works for arbitrary composite levels. -/
theorem frey_mazur (input : Count) (law : QuotientLaw) {g d : ℕ}
    (geo : ∃ P, Covers (3*g) d P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, D < n → ∀ f : A.torsion n →+ B.torsion n,
      Equivariant f → Function.Bijective f → ∃ u : A.Hom B, IsIsogeny u := by
  obtain ⟨D,pos,uniform⟩ := uniform_tate input law geo
  refine ⟨D,pos,?_⟩
  intro K _ _ degree A B ha hb n large f hf bij
  have t := uniform K degree A B ha hb n (pos.trans large)
  exact (t.2 f hf).2.2 (fun div => large.not_ge (Nat.le_of_dvd pos div)) bij

#print axioms frey_mazur
end Coleman.AV
end
