import frey_mazur.formal.Coordinates

set_option autoImplicit false
noncomputable section
namespace Coleman.Transport
open scoped Matrix
open Module AV Coleman.Blocks Coleman.Metric Coleman.Period Coleman.Reduction Coleman.Coordinates
variable {R : Type} [Ring R] {n p m : ℕ}

def Sends (p : ℕ) (F : Op n) (U V : Set (W n)) : Prop :=
  ∀ x ∈ U, ∃ y ∈ V, F x = (p : ℝ) • y

def Level (p m : ℕ) (P : Coord n) (F : Op n) : Prop :=
  ∀ z, ∃ w, F (pack P z) - (p : ℝ) • pack P z = (m : ℤ) • pack P w

def inversePair (p : ℕ) (F G : Op n) : Prop :=
  ∀ x, F (G x) = (p : ℝ)^2 • x

theorem transport {P : Coord n} {U V : Set (W n)} {F G : Op n}
    (hp : 0 < p) (right : inversePair p F G) (left : inversePair p G F)
    (adj : ∀ x y, B n (F x) y = B n x (G y))
    (forward : Sends p F U V) (back : Sends p G V U) (mark : Level p m P F) :
    ∃ u : W n ≃ₗ[ℝ] W n, Local.Marked (B n) (Period.base P p) p m U V u ∧
      (p : ℝ) • u.toLinearMap = F := by
  have nz : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have inv {a b : Op n} (h : inversePair p a b) (x : W n) :
      (p : ℝ)⁻¹ • a ((p : ℝ)⁻¹ • b x) = x := by
    rw [map_smul,h,sq,mul_smul,inv_smul_smul₀ nz,inv_smul_smul₀ nz]
  let u : W n ≃ₗ[ℝ] W n :=
    { ((p : ℝ)⁻¹ • F) with
      invFun := fun x => (p : ℝ)⁻¹ • G x
      left_inv := inv left
      right_inv := inv right }
  have hu (x) : (p : ℝ) • u x = F x := smul_inv_smul₀ nz _
  refine ⟨u,⟨?_,?_,?_⟩,LinearMap.ext hu⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z,hz,e⟩ := back _ hx
      have eq : u.symm (u x) = z := by
        change (p : ℝ)⁻¹ • G (u x) = z
        rw [e,inv_smul_smul₀ nz]
      rwa [← eq,u.symm_apply_apply] at hz
    · intro hx
      obtain ⟨y,hy,e⟩ := forward _ hx
      change (p : ℝ)⁻¹ • F x ∈ V
      rwa [e,inv_smul_smul₀ nz]
  · intro x y
    have h := adj x (F y)
    rw [left,← hu,← hu,map_smul,map_smul,LinearMap.smul_apply,
      map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 nz) h
  · rintro _ ⟨z,rfl⟩
    obtain ⟨w,e⟩ := mark z
    refine ⟨(p : ℤ) • pack P w,scaled P p _ ⟨w,rfl⟩,?_⟩
    change (p : ℤ) • (u ((p : ℤ) • pack P z) - (p : ℤ) • pack P z) = _
    rw [map_zsmul,← smul_sub,smul_comm (m : ℤ),← e,← hu,← smul_sub]
    rw [← Int.cast_smul_eq_zsmul ℝ (p : ℤ),Int.cast_natCast]
    simp only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast]

#print axioms transport

abbrev Four (R : Type) := Matrix Axis Axis R

def op (w : R →+* Sq n) (Z : Four R) : Op n :=
  assemble (fun k => w (Z (dst k) (src k)))

theorem row (w : R →+* Sq n) (Z : Four R) (x : W n) (a : Axis) :
    op w Z x a = ∑ b, Matrix.toLin' (w (Z a b)) (x b) := by
  simp only [op,entry,dst,src,Equiv.apply_symm_apply]

theorem inverse_pair {Z Y : Four R} (e : Z * Y = ((p : Four R)^2))
    (w : R →+* Sq n) : inversePair p (op w Z) (op w Y) := by
  intro x
  funext a
  rw [row]
  simp_rw [row,map_sum,← Matrix.toLin'_mul_apply,← map_mul]
  rw [Finset.sum_comm]
  have aux (b : Axis) : (∑ j, Matrix.toLin' (w (Z a j * Y j b)) (x b)) =
      Matrix.toLin' (w ((Z * Y) a b)) (x b) := by
    rw [Matrix.mul_apply,map_sum,map_sum,LinearMap.sum_apply]
  simp_rw [aux,e,← Nat.cast_pow,Matrix.natCast_apply]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,map_natCast,Matrix.toLin'_apply,Matrix.natCast_mulVec,Nat.cast_pow,Pi.smul_apply]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem adjoint {Z Y : Four R} (w : R →+* Sq n)
    (e : ∀ a b, w (Y b a) = (w (Z a b))ᵀ) (x y : W n) :
    B n (op w Z x) y = B n x (op w Y y) := by
  change ∑ a, (op w Z x a) ⬝ᵥ (y a) = ∑ b, (x b) ⬝ᵥ (op w Y y b)
  simp_rw [row,Matrix.toLin'_apply,sum_dotProduct,dotProduct_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [e,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

#print axioms inverse_pair
#print axioms adjoint

variable {V : Type} [AddCommGroup V]

/-- Periods modulo k and their action on geometric torsion. -/
structure Torsion (t : R →+* Rect n n) (ρ : R →+* AddMonoid.End V) where
  atLevel : ∀ k : ℕ, Space n k →+ V
  inj : ∀ k, 0 < k → Function.Injective (atLevel k)
  image : ∀ k, 0 < k → ∀ x : V, k • x = 0 ↔ ∃ y, atLevel k y = x
  mult : ∀ k, 0 < k → ∀ z, k • atLevel (k*k) (reduce (k*k) z) = atLevel k (reduce k z)
  comp : ∀ k, 0 < k → ∀ u z, atLevel k (Reduction.act k t u z) = ρ u (atLevel k z)

variable {t : R →+* Rect n n} {ρ : R →+* AddMonoid.End V} (c : Torsion t ρ)

def theta (k : ℕ) : L n →+ (Axis → V) where
  toFun z a := c.atLevel k (reduce k (z a))
  map_zero' := by funext a; simp
  map_add' u v := by funext a; simp

theorem theta_ker (hk : 0 < m) (z : L n) (h : theta c m z = 0) :
    ∃ w : L n, z = m • w := by
  have d (a : Axis) (j : Fin n) : (m : ℤ) ∣ z a j := by
    have e : c.atLevel m (reduce m (z a)) = 0 := congrFun h a
    have e' := c.inj m hk (e.trans (map_zero _).symm)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun e' j)
  choose w hw using d
  refine ⟨w,?_⟩
  funext a j
  rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul]
  exact hw a j

theorem theta_mult (hp : 0 < p) (z : L n) : p • theta c (p*p) z = theta c p z :=
  funext fun a => c.mult p hp (z a)

theorem theta_ann (hk : 0 < m) (z : L n) : m • theta c m z = 0 :=
  funext fun a => (c.image m hk _).mpr ⟨reduce m (z a),rfl⟩

def integral (t : R →+* Rect n n) (Z : Four R) (z : L n) : L n :=
  fun a => ∑ b, lattice t (Z a b) (z b)

def evaluate (ρ : R →+* AddMonoid.End V) (Z : Four R) (v : Axis → V) : Axis → V :=
  fun a => ∑ b, ρ (Z a b) (v b)

theorem on_torsion (hk : 0 < m) (Z : Four R) (z : L n) :
    evaluate ρ Z (theta c m z) = theta c m (integral t Z z) := by
  funext a
  change (∑ b, ρ (Z a b) (c.atLevel m (reduce m (z b)))) =
    c.atLevel m (reduce m (∑ b, lattice t (Z a b) (z b)))
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [act_reduce,c.comp m hk]

theorem on_periods (P : Coord n) (Z : Four R) (z : L n) :
    op (realAction P t) Z (pack P z) = pack P (integral t Z z) := by
  funext a
  rw [row]
  change (∑ b, Matrix.toLin' (realAction P t (Z a b)) (P (vec (z b)))) = P (vec (∑ b, lattice t (Z a b) (z b)))
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun b _ => intertwines P t _ _

/-- The pullback of a finite subgroup of points to a lattice. -/
def over (p : ℕ) (P : Coord n) (H : Set (Axis → V)) : Set (W n) :=
  {x | ∃ z : L n, pack P z = x ∧ theta c p z ∈ H}

/-- To compare the lattices, test an integral endomorphism on p²-torsion. -/
def Carries (ρ : R →+* AddMonoid.End V) (p : ℕ) (Z : Four R)
    (H J : Set (Axis → V)) : Prop :=
  ∀ x, p • x ∈ H → evaluate ρ Z x ∈ J

theorem sends (hp : 0 < p) (P : Coord n) (Z : Four R)
    {H J : Set (Axis → V)} (ann : ∀ x ∈ J, p • x = 0) (h : Carries ρ p Z H J) :
    Sends p (op (realAction P t) Z) (over c p P H) (over c p P J) := by
  rintro _ ⟨z,rfl,hz⟩
  have he := h (theta c (p*p) z) (by rwa [theta_mult c hp])
  rw [on_torsion c (Nat.mul_pos hp hp)] at he
  have h0 := ann _ he
  rw [theta_mult c hp] at h0
  obtain ⟨w,hw⟩ := theta_ker c hp _ h0
  rw [hw,map_nsmul,theta_mult c hp] at he
  refine ⟨_,⟨w,rfl,he⟩,?_⟩
  rw [on_periods,hw,map_nsmul,Nat.cast_smul_eq_nsmul]

include c in
theorem level (hm : 0 < m) (P : Coord n) (Z : Four R)
    (mark : ∀ x : Axis → V, m • x = 0 → evaluate ρ Z x = p • x) :
    Level p m P (op (realAction P t) Z) := by
  intro z
  have h := mark (theta c m z) (theta_ann c hm z)
  rw [on_torsion c hm] at h
  obtain ⟨w,hw⟩ := theta_ker c hm (integral t Z z - p • z)
    (by rw [map_sub,map_nsmul,h,sub_self])
  refine ⟨w,?_⟩
  rw [on_periods,Nat.cast_smul_eq_nsmul,← map_nsmul,← map_sub,hw,map_nsmul,natCast_zsmul]

#print axioms sends
#print axioms level

section
variable {Z Y : Four R} {H J : Set (Axis → V)} {w : R →+* Sq n}

structure Arrow (ρ : R →+* AddMonoid.End V) (w : R →+* Sq n) (p m : ℕ)
    (Z Y : Four R) (H J : Set (Axis → V)) : Prop where
  right : Z * Y = (p : Four R)^2
  left : Y * Z = (p : Four R)^2
  adj : ∀ a b, w (Y b a) = (w (Z a b))ᵀ
  forward : Carries ρ p Z H J
  back : Carries ρ p Y J H
  mark : ∀ x : Axis → V, m • x = 0 → evaluate ρ Z x = p • x

theorem of_arrow (hp : 0 < p) (hm : 0 < m) (P : Coord n)
    (ha : ∀ x ∈ H, p • x = 0) (ja : ∀ x ∈ J, p • x = 0)
    (h : Arrow ρ (realAction P t) p m Z Y H J) :
    ∃ u : W n ≃ₗ[ℝ] W n, Local.Marked (B n) (Period.base P p) p m
        (over c p P H) (over c p P J) u ∧
      (p : ℝ) • u.toLinearMap = op (realAction P t) Z := by
  exact transport hp (inverse_pair h.right _) (inverse_pair h.left _)
    (adjoint _ h.adj) (sends c hp _ _ ja h.forward) (sends c hp _ _ ha h.back)
    (level c hm _ _ h.mark)

variable (σ : RingAut R) (a : V →+ V)
  (equiv : ∀ u x, ρ (σ u) (a x) = a (ρ u x))
  (surj : Function.Surjective a)
  (stableH : ∀ x : Axis → V, a ∘ x ∈ H ↔ x ∈ H)
  (stableJ : ∀ x : Axis → V, a ∘ x ∈ J ↔ x ∈ J)

def conjugate (Z : Four R) : Four R := σ.toRingHom.mapMatrix Z

include equiv in
theorem conjugate_eval (Z : Four R) (x : Axis → V) :
    evaluate ρ (conjugate σ Z) (a ∘ x) = a ∘ evaluate ρ Z x := by
  funext j
  change (∑ b, ρ (σ (Z j b)) (a (x b))) = a (∑ b, ρ (Z j b) (x b))
  simp only [equiv,map_sum]

theorem act_smul (x : Axis → V) (p : ℕ) : p • (a ∘ x) = a ∘ (p • x) :=
  funext fun b => (map_nsmul a p (x b)).symm

include surj in
theorem vec_surj (x : Axis → V) : ∃ z, x = a ∘ z := by
  choose z hz using fun b => surj (x b)
  exact ⟨z,(funext hz).symm⟩

include stableH stableJ equiv surj in
theorem conjugate_carries (h : Carries ρ p Z H J) :
    Carries ρ p (conjugate σ Z) H J := by
  intro x
  obtain ⟨x,rfl⟩ := vec_surj a surj x
  rw [act_smul,stableH,conjugate_eval σ a equiv,stableJ]
  exact h x

include stableH stableJ equiv surj in
theorem conjugate_arrow (inj : Function.Injective a)
    (ros : ∀ u v, w v = (w u)ᵀ → w (σ v) = (w (σ u))ᵀ)
    (h : Arrow ρ w p m Z Y H J) : Arrow ρ w p m (conjugate σ Z) (conjugate σ Y) H J := by
  refine ⟨?_,?_,fun j k => ros _ _ (h.adj j k),?_,?_,?_⟩
  · rw [conjugate,conjugate,← map_mul,h.right,map_pow,map_natCast]
  · rw [conjugate,conjugate,← map_mul,h.left,map_pow,map_natCast]
  · exact conjugate_carries σ a equiv surj stableH stableJ h.forward
  · exact conjugate_carries σ a equiv surj stableJ stableH h.back
  · intro x
    obtain ⟨x,rfl⟩ := vec_surj a surj x
    rw [act_smul,conjugate_eval σ a equiv,act_smul]
    intro hx
    have e : m • x = 0 := funext fun j => inj
      ((congrFun hx j).trans (map_zero a).symm)
    rw [h.mark x e]

#print axioms of_arrow
#print axioms conjugate_arrow
end
end Coleman.Transport
end
