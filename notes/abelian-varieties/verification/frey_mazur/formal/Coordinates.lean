import frey_mazur.formal.Reduction
import frey_mazur.formal.Blocks
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Period
open Matrix Module Coleman.Metric Coleman.Blocks
variable {n r p : ℕ}

abbrev Λ (n : ℕ) := Fin n → ℤ
abbrev L (n : ℕ) := Axis → Λ n
abbrev RealSpace (n : ℕ) := Fin n → ℝ
abbrev Coord (n : ℕ) := RealSpace n ≃ₗ[ℝ] RealSpace n

variable (P : Coord n)

def vec : Λ n →+ RealSpace n where
  toFun x i := x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

def pack : L n →+ W n where
  toFun z a := P (vec (z a))
  map_zero' := by funext a; simp
  map_add' x y := by funext i; simp

theorem pack_inj : Function.Injective (pack P) := by
  intro u v h
  funext a i
  have eq : vec (u a) = vec (v a) := P.injective (congrFun h a)
  exact Int.cast_injective (α := ℝ) (congrFun eq i)

def ambient := (pack P).range

def base (p : ℕ) : AddSubgroup (W n) := ((zsmulAddGroupHom (p : ℤ)).comp (pack P)).range

theorem scaled (p : ℕ) (x : W n) (h : x ∈ ambient P) : (p : ℤ) • x ∈ base P p := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨z,rfl⟩

def flatten (D : Type) [CommRing D] (n : ℕ) :
    (Axis → Fin n → D) ≃ₗ[D] (Fin (4*n) → D) where
  toFun z i := z (index n i).1 (index n i).2
  invFun z a j := z ((index n).symm (a,j))
  left_inv z := by funext a j; simp
  right_inv z := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def intBasis (n : ℕ) := Basis.ofEquivFun (flatten ℤ n)
def realBasis := (Basis.ofEquivFun (flatten ℝ n)).map (LinearEquiv.piCongrRight fun _ => P)

theorem agree (i : Fin (4*n)) : pack P (intBasis n i) = realBasis P i := by
  funext a
  simp only [realBasis,Basis.map_apply,LinearEquiv.piCongrRight_apply,intBasis,Basis.coe_ofEquivFun]
  apply congrArg P
  funext j
  change (((Pi.single i (1 : ℤ) : Fin (4*n) → ℤ) ((index n).symm (a,j)) : ℤ) : ℝ) =
    (Pi.single i (1 : ℝ) : Fin (4*n) → ℝ) ((index n).symm (a,j))
  simp only [Pi.single_apply]
  split <;> simp

theorem spans (hp : 0 < p) : Submodule.span ℝ (base P p : Set (W n)) = ⊤ := by
  apply top_unique
  rw [← (realBasis P).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← agree]
  let x := pack P (intBasis n i)
  let U := Submodule.span ℝ (base P p : Set (W n))
  have m : (p : ℝ) • x ∈ U := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (show p • x ∈ base P p from by
      simpa only [natCast_zsmul] using scaled P p x ⟨_,rfl⟩)
  have h := U.smul_mem (p : ℝ)⁻¹ m
  rw [inv_smul_smul₀ (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0)] at h
  exact h

def inverse : Sq n := LinearMap.toMatrix' P.symm.toLinearMap

theorem coord (z : L n) (a : Axis) (i : Fin n) :
    (z a i : ℝ) ^ 2 ≤ hs (inverse P) * B n (pack P z) (pack P z) := by
  let x := pack P z
  have e : (inverse P *ᵥ x a) = vec (z a) := by
    change Matrix.toLin' (LinearMap.toMatrix' P.symm.toLinearMap) (P (vec (z a))) = _
    rw [Matrix.toLin'_toMatrix']
    exact P.symm_apply_apply _
  have hi : (z a i : ℝ) = ∑ j, inverse P i j * x a j := congrFun e.symm i
  rw [hi,Bsq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (inverse P i) (x a)).trans
    (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hs_nonneg _))
  · exact Finset.single_le_sum (f := fun b => ∑ j, inverse P b j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun b => ∑ j, x b j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem finite (c : ℝ) : {x ∈ ambient P | B n x x ≤ c}.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt (hs (inverse P)*c + 1)
  let S := Set.Icc (-(m : ℤ)) (m : ℤ)
  let T : Set (Λ n) := Set.univ.pi (fun _ => S)
  let U : Set (L n) := Set.univ.pi (fun _ => T)
  have ft : T.Finite := Set.Finite.pi (fun _ => Set.finite_Icc ..)
  have fu : U.Finite := Set.Finite.pi (fun _ => ft)
  apply (fu.image (pack P)).subset
  rintro x ⟨⟨z,rfl⟩,hx⟩
  refine ⟨z,?_,rfl⟩
  intro a _ i _
  have h := (coord P z a i).trans (mul_le_mul_of_nonneg_left hx (hs_nonneg _))
  have t : -(m : ℝ) ≤ (z a i : ℝ) ∧ (z a i : ℝ) ≤ (m : ℝ) := by
    constructor <;> nlinarith [sq_nonneg ((z a i : ℝ)-1),sq_nonneg ((z a i : ℝ)+1)]
  change -(m : ℤ) ≤ z a i ∧ z a i ≤ (m : ℤ)
  exact_mod_cast t

#print axioms agree
#print axioms spans
#print axioms finite
end Coleman.Period
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Split
open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  (i : k) (hi : i^2 = -1) (h : (2 : k) ≠ 0)

def first (x y : V) := (2 : k)⁻¹ • (x - i • y)
def last (x y : V) := x + i • y

def mix (z : Fin 4 → V) : Quad V :=
  ((first i (z 0) (z 1),first i (z 2) (z 3)),
    (last i (z 0) (z 1),last i (z 2) (z 3)))

theorem natural (c : Module.End k V) (z : Fin 4 → V) :
    mix i (c ∘ z) = diag c (mix i z) := by simp [mix,first,last,diag]

theorem zero : mix i (0 : Fin 4 → V) = 0 := by simp [mix,first,last]

include hi h in
theorem plane (u v : V) : ∃ x y, first i x y = u ∧ last i x y = v := by
  let z := (2 : k)⁻¹ • v
  have ez : z+z = v := by
    rw [← two_smul k]
    exact smul_inv_smul₀ h v
  refine ⟨u+z,i • (u-z),?_,?_⟩
  · rw [first,← mul_smul,← sq,hi,neg_one_smul,sub_neg_eq_add,
      show u + z + (u - z) = u+u by abel,← two_smul k,inv_smul_smul₀ h]
  · rw [last,← mul_smul,← sq,hi,neg_one_smul,
      show u + z + -(u - z) = z+z by abel,ez]

include hi h in
theorem onto : Function.Surjective (mix (V := V) i) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  obtain ⟨x,y,hx,hy⟩ := plane i hi h a c
  obtain ⟨u,v,hu,hv⟩ := plane i hi h b d
  refine ⟨![x,y,u,v],?_⟩
  change ((first i x y,first i u v),(last i x y,last i u v)) = _
  rw [hx,hy,hu,hv]

include hi h in
theorem plane_form (b : LinearMap.BilinForm k V) (x y u v : V) :
    b (first i x y) (last i u v) + b (last i x y) (first i u v) = b x u + b y v := by
  simp only [first,last,map_smul,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linear_combination -2 * b y v * hi

include hi h in
theorem form (b : LinearMap.BilinForm k V) (x y : Fin 4 → V) :
    hyper b (mix i x) (mix i y) =
      b (x 0) (y 0) + b (x 1) (y 1) + b (x 2) (y 2) + b (x 3) (y 3) := by
  have e := plane_form i hi h b (x 0) (x 1) (y 0) (y 1)
  have f := plane_form i hi h b (x 2) (x 3) (y 2) (y 3)
  simp only [hyper,mix]
  linear_combination e + f

#print axioms natural
#print axioms onto
#print axioms form
end Coleman.Split
end

set_option autoImplicit false
noncomputable section
namespace Coleman.Coordinates
open AV Matrix Module Coleman.Metric Coleman.Blocks Coleman.Period Coleman.Reduction
variable {n r p : ℕ} [Fact p.Prime] {R : Type} [Ring R]
variable (P : Coord n) (i : ZMod p)

def unpack (x : W n) : L n := Function.invFun (pack P) x

theorem unpack_pack (z : L n) : unpack P (pack P z) = z :=
  Function.leftInverse_invFun (pack_inj P) z

def red (x : W n) : Quad (Space n p) := Split.mix i (reduce p ∘ unpack P x)

theorem mixed (z : L n) : red P i (pack P z) = Split.mix i (reduce p ∘ z) := by
  rw [red,unpack_pack]

theorem surj (hi : i^2 = -1) (h : (2 : ZMod p) ≠ 0) :
    ∀ z, ∃ x ∈ ambient P, red P i x = z := by
  intro z
  obtain ⟨v,rfl⟩ := Split.onto i hi h z
  choose f hf using fun a => Reduction.onto p (v a)
  exact ⟨pack P f,⟨f,rfl⟩,by rw [mixed,show reduce p ∘ f = v from funext hf]⟩

theorem zero (x : W n) (h : x ∈ Period.base P p) :
    x ∈ ambient P ∧ red P i x = 0 := by
  obtain ⟨z,rfl⟩ := h
  change (p : ℤ) • pack P z ∈ ambient P ∧ red P i ((p : ℤ) • pack P z) = 0
  rw [← map_zsmul]
  refine ⟨⟨_,rfl⟩,?_⟩
  have e : reduce p ∘ ((p : ℤ) • z) = 0 := by
    funext a j
    change (((p : ℤ) * z a j : ℤ) : ZMod p) = 0
    simp
  rw [mixed,e,Split.zero]

def Intertwines (t : R →+* Rect n n) (w : R →+* Sq n) : Prop :=
  ∀ x z, Matrix.toLin' (w x) (P (vec z)) = P (vec (lattice t x z))

theorem insert (b : Basis (Fin r) ℤ R) {t : R →+* Rect n n} {w : R →+* Sq n}
    (e : Intertwines P t w) (k : Tag) (x : R) (z : L n) :
    block b w k (rat b x) (pack P z) =
      pack P (fun j => if j = dst k then lattice t x (z (src k)) else 0) := by
  change Blocks.single k (extQ b w (rat b x)) (pack P z) = _
  rw [extQ_rat]
  funext a
  change (if a = dst k then Matrix.toLin' (w x) (P (vec (z (src k)))) else 0) =
    P (vec (if a = dst k then lattice t x (z (src k)) else 0))
  split
  · exact e _ _
  · rw [map_zero,map_zero]

def phi (n p : ℕ) (j : Fin n) : Space n p →ₗ[ZMod p] ZMod p := LinearMap.proj j

theorem axes (b : Basis (Fin r) ℤ R) {t : R →+* Rect n n} {w : R →+* Sq n}
    (e : Intertwines P t w) :
    Local.Axes (rat b) (Reduction.act p t) (phi n p) (ambient P) (red P i) (block b w) := by
  refine Local.Axes.make (Λ n) inferInstance (lattice t) (reduce p) (Reduction.onto p)
    (act_reduce p t) ?_ (pack P) (fun _ => Iff.rfl) (4*n) (intBasis n) (realBasis P)
    (agree P) src dst (insert P b e) (Split.mix i) (mixed P i) (Split.natural i)
  intro j
  exact ⟨(LinearMap.proj j : Λ n →ₗ[ℤ] ℤ).toAddMonoidHom,fun _ => rfl⟩

#print axioms surj
#print axioms zero
#print axioms axes

def forward : Sq n := LinearMap.toMatrix' P.toLinearMap

theorem cancel (P : Coord n) : forward P.symm * forward P = 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,forward,forward,Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  exact LinearMap.ext (fun x => P.symm_apply_apply x)

def realAction (t : R →+* Rect n n) : R →+* Sq n where
  toFun x := forward P * (Int.castRingHom ℝ).mapMatrix (t x) * forward P.symm
  map_zero' := by rw [map_zero,map_zero,mul_zero,zero_mul]
  map_one' := by
    rw [map_one,map_one,mul_one]
    exact cancel P.symm
  map_add' x y := by rw [map_add,map_add,mul_add,add_mul]
  map_mul' x y := by
    rw [map_mul,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (forward P.symm) (forward P),cancel,one_mul]

theorem real_inj {t : R →+* Rect n n} (inj : Function.Injective t) :
    Function.Injective (realAction P t) := by
  intro u v h
  change forward P * (Int.castRingHom ℝ).mapMatrix (t u) * forward P.symm =
    forward P * (Int.castRingHom ℝ).mapMatrix (t v) * forward P.symm at h
  have e := congrArg (fun m => forward P.symm * m * forward P) h
  simp only [← mul_assoc,cancel,one_mul] at e
  rw [mul_assoc,cancel,mul_one,mul_assoc,cancel,mul_one] at e
  apply inj
  apply Matrix.ext
  intro j k
  exact Int.cast_injective (α := ℝ) (congrArg (fun m => m j k) e)

theorem real_trace (t : R →+* Rect n n) (x : R) :
    trace (realAction P t x) = (traceT t x : ℝ) := by
  change trace (forward P * (Int.castRingHom ℝ).mapMatrix (t x) * forward P.symm) = _
  rw [trace_mul_comm,← mul_assoc,cancel,one_mul]
  change (∑ i, ((t x i i : ℤ) : ℝ)) = ((∑ i, t x i i : ℤ) : ℝ)
  rw [Int.cast_sum]

theorem intertwines (t : R →+* Rect n n) : Intertwines P t (realAction P t) := by
  intro x z
  change Matrix.toLin' (forward P * (Int.castRingHom ℝ).mapMatrix (t x) * forward P.symm)
    (P (vec z)) = P (vec (lattice t x z))
  rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply,forward,forward,
    Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
  change P (Matrix.toLin' _ (P.symm (P (vec z)))) = _
  rw [P.symm_apply_apply]
  apply congrArg P
  funext k
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) (t x) z k).symm

#print axioms real_inj
#print axioms real_trace
#print axioms intertwines

theorem split_prime (hp : p ≡ 1 [MOD 4]) (gt : 2 < p) :
    (∃ i : ZMod p, i^2 = -1) ∧ (2 : ZMod p) ≠ 0 := by
  have he : p % 4 = 1 := hp
  obtain ⟨i,e⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  refine ⟨⟨i,by rw [sq,← e]⟩,?_⟩
  have h := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
    (fun hd => gt.not_ge (Nat.le_of_dvd (by decide) hd))
  exact_mod_cast h

#print axioms split_prime
end Coleman.Coordinates
end
