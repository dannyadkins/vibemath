import frey_mazur.formal.IntegralForm
import frey_mazur.formal.Rosati

set_option autoImplicit false
noncomputable section
namespace Coleman.Riemann
open AV Period Matrix IntegralForm
open scoped Matrix
variable {a b : ℕ}

def real (M : Rect a a) (x y : RealSpace a) : ℝ :=
  x ⬝ᵥ (((Int.castRingHom ℝ).mapMatrix M) *ᵥ y)

theorem real_vec (M : Rect a a) (x y : Λ a) :
    real M (vec x) (vec y) = (form M x y : ℝ) := by
  have e : vec (M *ᵥ y) = ((Int.castRingHom ℝ).mapMatrix M) *ᵥ vec y :=
    funext (RingHom.map_mulVec (Int.castRingHom ℝ) M y)
  rw [real,← e]
  simp only [form,dotProduct,Int.cast_sum,Int.cast_mul]
  rfl

theorem expand (x : RealSpace a) : x = ∑ i, x i • vec (Pi.single i 1 : Λ a) := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [Period.vec]
  · intro i _ hi
    simp [Period.vec,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem extend (M : Rect a a) (N : Rect b b)
    (Q : RealSpace a →ₗ[ℝ] RealSpace b) (R : RealSpace b →ₗ[ℝ] RealSpace a)
    (D : ℕ) (h : ∀ x y, real M (vec x) (R (vec y)) = D • real N (Q (vec x)) (vec y))
    (x : RealSpace a) (y : RealSpace b) :
    real M x (R y) = D • real N (Q x) y := by
  have H (v : Λ a) : real M (vec v) (R y) = D • real N (Q (vec v)) y := by
    rw [expand y]
    simp only [real,map_sum,mulVec_sum,dotProduct_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,mulVec_smul,dotProduct_smul,mulVec_smul,dotProduct_smul,
      smul_comm D (y i)]
    exact congrArg (fun c : ℝ => y i • c) (h v (Pi.single i 1))
  rw [expand x]
  simp only [real,map_sum,sum_dotProduct,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_dotProduct,smul_dotProduct,smul_comm D (x i)]
  exact congrArg (fun c : ℝ => x i • c) (H (Pi.single i 1))

#print axioms real_vec
#print axioms extend

/-- Riemann bilinear relations in a basis of the period lattice. -/
structure Data (a : ℕ) where
  J : Module.End ℝ (RealSpace a)
  complex : ∀ v, J (J v) = -v
  M : Rect a a
  skew : Mᵀ = -M
  symm : ∀ x y, real M x (J y) = real M y (J x)
  pos : ∀ x, x ≠ 0 → 0 < real M x (J x)

namespace Data
variable (H : Data a) (G : Data b)

theorem alt (x y : RealSpace a) : real H.M x y = -real H.M y x := by
  have sk : ((Int.castRingHom ℝ).mapMatrix H.M)ᵀ = -((Int.castRingHom ℝ).mapMatrix H.M) := by
    change (Int.castRingHom ℝ).mapMatrix H.Mᵀ = _
    rw [H.skew,map_neg]
  unfold real
  rw [← Matrix.dotProduct_transpose_mulVec _ y x,sk,neg_mulVec,dotProduct_neg]

theorem move (x y : RealSpace a) : real H.M (H.J x) y = -real H.M x (H.J y) := by
  rw [H.alt,H.symm y x]

theorem separate {y z : RealSpace a} (e : ∀ x, real H.M x y = real H.M x z) : y = z := by
  by_contra ne
  have h := (H.pos _ (sub_ne_zero.mpr ne)).ne'
  apply h
  rw [H.alt,real,mulVec_sub,dotProduct_sub]
  exact neg_eq_zero.mpr (sub_eq_zero.mpr (e _))

theorem det : H.M.det ≠ 0 := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix H.M).mulVec := by
    intro x y eq
    exact H.separate fun z => congrArg (fun v => z ⬝ᵥ v) eq
  have nz := (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)))
  intro z
  exact nz (by rw [← RingHom.map_det,z,map_zero])

def metric : LinearMap.BilinForm ℝ (RealSpace a) where
  toFun x := {
    toFun := fun y => real H.M x (H.J y)
    map_add' := by intro y z; rw [map_add,real,mulVec_add,dotProduct_add]; rfl
    map_smul' := by intro c y; rw [map_smul,real,mulVec_smul,dotProduct_smul]; rfl }
  map_add' := by
    intro y z
    apply LinearMap.ext
    intro x
    exact add_dotProduct y z _
  map_smul' := by
    intro c y
    apply LinearMap.ext
    intro x
    exact smul_dotProduct c y _

theorem frame : ∃ P : Coord a, ∀ x y, P x ⬝ᵥ P y = real H.M x (H.J y) :=
  Rosati.orthonormal H.metric H.symm H.pos

theorem commute (Q : RealSpace a →ₗ[ℝ] RealSpace b) (R : RealSpace b →ₗ[ℝ] RealSpace a)
    (D : ℕ) (h : ∀ x y, real H.M x (R y) = D • real G.M (Q x) y)
    (lin : ∀ x, Q (H.J x) = G.J (Q x)) (y : RealSpace b) :
    R (G.J y) = H.J (R y) := by
  apply H.separate
  intro x
  rw [h,← neg_neg (real H.M x (H.J _)),← H.move,h,lin,G.move,smul_neg,neg_neg]

#print axioms move
#print axioms det
#print axioms frame
#print axioms commute
end Data

def adj (M : Rect a a) (N : Rect b b) (Q : Rect b a) : Rect a b :=
  M.det • (M.adjugate * (Qᵀ * N))

theorem adj_eq (M : Rect a a) (N : Rect b b) (Q : Rect b a) (x : Λ a) (y : Λ b) :
    form M x (adj M N Q *ᵥ y) = M.det.natAbs ^ 2 • form N (Q *ᵥ x) y := by
  rw [form,form,adj,smul_mulVec,mulVec_smul,← mulVec_mulVec,
    mulVec_mulVec _ M M.adjugate,mul_adjugate,smul_mulVec,one_mulVec,← mulVec_mulVec,
    dotProduct_smul,dotProduct_smul,dotProduct_mulVec,vecMul_transpose,
    smul_smul,← natCast_zsmul,Nat.cast_pow,Int.natAbs_pow_two,sq]

def lift (A : Rect a b) : RealSpace b →ₗ[ℝ] RealSpace a :=
  Matrix.toLin' (A.map (Int.castRingHom ℝ))

theorem lift_eq (A : Rect a b) (z : Λ b) : lift A (Period.vec z) = Period.vec (A *ᵥ z) :=
  (funext (RingHom.map_mulVec (Int.castRingHom ℝ) A z)).symm

#print axioms adj_eq
#print axioms lift_eq
end Coleman.Riemann
end
