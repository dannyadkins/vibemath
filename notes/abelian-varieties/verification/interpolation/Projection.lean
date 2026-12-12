import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Hom

/-!
A single trace projection on rational homology works for every
quotient lattice on which the input operator is integral.
-/
set_option autoImplicit false
namespace Interpolation
variable {S : Type*} [Ring S] {T : S →+ ℚ} {R : Subring S} {D : ℕ}

/-- R is the common rational algebra. O is the integral endomorphism
order of a variety in its isogeny class, transported to the common space. -/
structure Model (T : S →+ ℚ) (R : Subring S) (D : ℕ) (O : Subring S) : Prop where
  le : O ≤ R
  full : ∀ x ∈ R, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ O
  dual : ∀ f : O →+ ℤ, ∃ z ∈ O, ∀ a : O, T (z * a.val) = D • (f a : ℚ)

def Integral (T : S →+ ℚ) (O : Subring S) (w : S) : Prop :=
  ∀ a ∈ O, ∃ m : ℤ, T (w * a) = m

def Projects (T : S →+ ℚ) (R : Subring S) (D : ℕ) (w z : S) : Prop :=
  z ∈ R ∧ ∀ x ∈ R, T (z * x) = D • T (w * x)

def Separates (T : S →+ ℚ) (R : Subring S) : Prop :=
  ∀ x ∈ R, (∀ a ∈ R, T (x * a) = 0) → x = 0

theorem on_order {O : Subring S} {w : S} (h : Model T R D O) (hw : Integral T O w) :
    ∃ z ∈ O, Projects T R D w z := by
  choose m hm using fun a : O => hw a.val a.property
  let f : O →+ ℤ := {
    toFun := m
    map_zero' := by
      apply Int.cast_injective (α := ℚ)
      rw [← hm]
      simp
    map_add' := by
      intro a b
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, ← hm, ← hm, ← hm]
      simp [mul_add] }
  obtain ⟨z,hz,he⟩ := h.dual f
  refine ⟨z,hz,h.le hz,?_⟩
  intro x hx
  obtain ⟨n,hn,hnx⟩ := h.full x hx
  have eq := he ⟨n • x,hnx⟩
  change T (z * (n • x)) = D • (m ⟨n • x,hnx⟩ : ℚ) at eq
  rw [← hm] at eq
  change T (z * (n • x)) = D • T (w * (n • x)) at eq
  rw [mul_smul_comm, mul_smul_comm, map_nsmul, map_nsmul] at eq
  simp only [nsmul_eq_mul] at eq ⊢
  rw [mul_left_comm (D : ℚ) (n : ℚ)] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) eq

theorem unique (sep : Separates T R) {w z y : S}
    (p : Projects T R D w z) (q : Projects T R D w y) : z = y := by
  apply sub_eq_zero.mp
  apply sep _ (R.sub_mem p.1 q.1)
  intro a ha
  rw [sub_mul,map_sub,p.2 a ha,q.2 a ha,sub_self]

theorem simultaneous {O : Subring S} {w : S} (sep : Separates T R)
    (h : Model T R D O) (hw : Integral T O w) :
    ∃ z ∈ O, Projects T R D w z ∧
      ∀ U : Subring S, Model T R D U → Integral T U w → z ∈ U := by
  obtain ⟨z,hz,p⟩ := on_order h hw
  refine ⟨z,hz,p,?_⟩
  intro U hu hwu
  obtain ⟨y,hy,q⟩ := on_order hu hwu
  exact (unique sep p q).symm ▸ hy

/-- For w(x,y) = (0,t(x)-y), the two identities with the B-axis
projection force the lower row of the answer to have the form (u,-D). -/
theorem blocks (cyclic : ∀ a b, T (a * b) = T (b * a))
    (sep : Separates T R) {w z e : S} (p : Projects T R D w z) (he : e ∈ R)
    (left : e * w = w) (right : w * e = -e) :
    e * z = z ∧ z * e = -(D • e) := by
  constructor
  · apply sub_eq_zero.mp
    apply sep _ (R.sub_mem (R.mul_mem he p.1) p.1)
    intro a ha
    rw [sub_mul, map_sub, mul_assoc, cyclic e, mul_assoc, p.2 _ (R.mul_mem ha he),
      ← mul_assoc w a e, cyclic _ e, ← mul_assoc, left, p.2 a ha, sub_self]
  · apply sub_eq_zero.mp
    apply sep _ (R.sub_mem (R.mul_mem p.1 he) (R.neg_mem (R.nsmul_mem he D)))
    intro a ha
    rw [sub_mul, map_sub, mul_assoc, p.2 _ (R.mul_mem he ha), ← mul_assoc w,
      right, neg_mul, map_neg, neg_mul, smul_mul_assoc, map_neg, map_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, mul_neg, sub_self]

variable {A B ι : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Each U i is a quotient order. The hypotheses link these orders to
their torsion subgroups and supply integrality tests for a single w. -/
theorem interpolate {O : Subring S}
    (sep : Separates T R) (cyclic : ∀ a b, T (a * b) = T (b * a))
    (h : Model T R D O) (e : O)
    (ρ : O →+* AddMonoid.End (A × B)) (axis : ∀ v : A × B, ρ e v = (0,v.2))
    (L : ι → AddSubgroup (A × B)) (U : ι → Subring S)
    (models : ∀ i, Model T R D (U i))
    (stability : ∀ (i : ι) (z : O), z.val ∈ U i → ∀ v ∈ L i, ρ z v ∈ L i)
    (w : S) (hw : Integral T O w)
    (t : A →+ B) (fits : ∀ i x y, (x,y) ∈ L i → (x,t x) ∈ L i)
    (tests : ∀ i, (∀ x y, (x,y) ∈ L i → (0,t x - y) ∈ L i) → Integral T (U i) w)
    (left : e.val * w = w) (right : w * e.val = -e.val) :
    ∃ z : O, ∃ u : A →+ B, (∀ x y, ρ z (x,y) = (0,u x - D • y)) ∧
      ∀ i x y, (x,y) ∈ L i → (D • x,u x) ∈ L i := by
  obtain ⟨z,hz,p,all⟩ := simultaneous sep h hw
  obtain ⟨l,r⟩ := blocks cyclic sep p (h.le e.property) left right
  let a : O := ⟨z,hz⟩
  have al : e * a = a := Subtype.ext l
  have ar : a * e = -(D • e) := by
    apply Subtype.ext
    simpa [a] using r
  let u := (AddMonoidHom.snd A B).comp ((ρ a).comp (AddMonoidHom.inl A B))
  have eq (x : A) (y : B) : ρ a (x,y) = (0,u x - D • y) := by
    have hx : ρ a (x,0) = (0,u x) := by
      have k := congrArg (fun b : O => ρ b (x,0)) al
      change ρ (e * a) (x,0) = _ at k
      rw [map_mul] at k
      change ρ e (ρ a (x,0)) = _ at k
      rw [axis] at k
      exact k.symm
    have hy : ρ a (0,y) = (0,-(D • y)) := by
      have k := congrArg (fun b : O => ρ b (0,y)) ar
      change ρ (a * e) (0,y) = ρ (-(D • e)) (0,y) at k
      rw [map_mul, map_neg, map_nsmul] at k
      change ρ a (ρ e (0,y)) = -(D • ρ e (0,y)) at k
      rw [axis] at k
      simpa using k
    rw [show (x,y) = (x,0) + (0,y) by simp, map_add, hx, hy]
    simp [sub_eq_add_neg]
  refine ⟨a,u,eq,?_⟩
  intro i x y xy
  have test : Integral T (U i) w := by
    apply tests i
    intro s b sb
    simpa using (L i).sub_mem (fits i s b sb) sb
  have stable := stability i a (all _ (models i) test) (x,y) xy
  rw [eq] at stable
  simpa using (L i).add_mem stable ((L i).nsmul_mem xy D)

#print axioms blocks
#print axioms interpolate
#print axioms on_order
#print axioms unique
#print axioms simultaneous
end Interpolation
