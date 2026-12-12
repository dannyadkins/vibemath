import Mathlib.RingTheory.Unramified.Finite
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.RingHom.Flat

set_option autoImplicit false
noncomputable section
namespace Coleman
open scoped TensorProduct

section
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (Ω : Type) [Field Ω]

/-- A finite list of products giving the delta function on each fibre. -/
theorem diagonal_functions :
    ∃ (n : ℕ) (a b : Fin n → S), ∀ x y : S →+* Ω,
      (∀ r, x (algebraMap R S r) = y (algebraMap R S r)) →
      (x = y → ∑ i, x (a i) * y (b i) = 1) ∧
      (x ≠ y → ∑ i, x (a i) * y (b i) = 0) := by
  obtain ⟨t,ht,one⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := S)).mp inferInstance
  obtain ⟨n,a,b,eq⟩ := TensorProduct.exists_sum_tmul_eq t
  refine ⟨n,a,b,?_⟩
  intro x y h
  constructor
  · rintro rfl
    have e := congrArg x one
    simpa only [eq,map_sum,Algebra.TensorProduct.lmul'_apply_tmul,map_mul,map_one] using e
  · intro ne
    obtain ⟨s,hs⟩ := Function.ne_iff.mp (show (y : S → Ω) ≠ x from
      fun e => ne (RingHom.ext (fun s => congrFun e.symm s)))
    let _ : Algebra R Ω := (x.comp (algebraMap R S)).toAlgebra
    let u : S →ₐ[R] Ω := ⟨x,fun _ => rfl⟩
    let v : S →ₐ[R] Ω := ⟨y,fun r => (h r).symm⟩
    let p := Algebra.TensorProduct.productMap u v
    have e := congrArg p (ht s)
    simp only [eq,map_sum,map_mul,map_sub,p,Algebra.TensorProduct.productMap_apply_tmul,
      map_one,one_mul,mul_one,map_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hs)

end

namespace Orbit
variable {S Ω P H : Type} [CommRing S] [Field Ω] [AddCommGroup H] [Fintype H]

/-- Points of one affine open over an algebraically closed field.
The sum along each orbit must be a regular function over the ground
field. The structure does not specify a candidate quotient. -/
structure Chart (S Ω P H : Type) [CommRing S] [Field Ω] [AddCommGroup H] [Fintype H] where
  ev : P → S →+* Ω
  ext : ∀ a b, (∀ x, ev x a = ev x b) → a = b
  separate : Function.Injective ev
  move : H → P → P
  free : ∀ x, Function.Injective (fun h => move h x)
  zero : ∀ x, move 0 x = x
  add : ∀ h k x, move (h+k) x = move h (move k x)
  regular : ∀ s, ∃ t, ∀ x, ev x t = ∑ h : H, ev (move h x) s

variable (C : Chart S Ω P H)
def fixed : Subring S where
  carrier := {s | ∀ h x, C.ev (C.move h x) s = C.ev x s}
  zero_mem' := fun _ _ => by rw [map_zero,map_zero]
  one_mem' := fun _ _ => by rw [map_one,map_one]
  add_mem' {a b} ha hb := fun h x => by rw [map_add,map_add,ha h x,hb h x]
  mul_mem' {a b} ha hb := fun h x => by rw [map_mul,map_mul,ha h x,hb h x]
  neg_mem' {a} ha := fun h x => by rw [map_neg,map_neg,ha h x]

theorem sum_fixed (s : S) :
    ∃ t : fixed C, ∀ x, C.ev x t = ∑ h : H, C.ev (C.move h x) s := by
  obtain ⟨t,ht⟩ := C.regular s
  refine ⟨⟨t,?_⟩,ht⟩
  intro h x
  rw [ht,ht]
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun k => by rw [← C.add]; rfl

def transfer (b : S) : S →ₗ[fixed C] (fixed C) where
  toFun s := (sum_fixed C (b*s)).choose
  map_add' s t := by
    apply Subtype.ext
    apply C.ext
    intro x
    rw [(sum_fixed C _).choose_spec]
    change _ = C.ev x ((sum_fixed C (b*s)).choose.val + (sum_fixed C (b*t)).choose.val)
    rw [map_add,(sum_fixed C _).choose_spec,(sum_fixed C _).choose_spec,mul_add]
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' r s := by
    apply Subtype.ext
    apply C.ext
    intro x
    change C.ev x (sum_fixed C (b*(r.val*s))).choose.val =
      C.ev x (r.val * (sum_fixed C (b*s)).choose.val)
    rw [(sum_fixed C _).choose_spec,map_mul,(sum_fixed C _).choose_spec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_left_comm,map_mul,r.property h x]

theorem eval_transfer (b s : S) (x : P) :
    C.ev x (transfer C b s) = ∑ h : H, C.ev (C.move h x) (b*s) :=
  (sum_fixed C _).choose_spec x

variable (R : Type) [CommRing R] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]

/-- The same diagonal tensor gives a dual basis over the invariant ring
and separates any two distinct orbits. -/
theorem splitting (over : ∀ r, algebraMap R S r ∈ fixed C) :
    Module.Projective (fixed C) S ∧
    ∀ x y : P, (∀ t : fixed C, C.ev x t = C.ev y t) ↔ ∃ h, C.move h x = y := by
  classical
  obtain ⟨n,a,b,delta⟩ := diagonal_functions R S Ω
  have orbit (r : R) (h : H) (x : P) :
      C.ev (C.move h x) (algebraMap R S r) = C.ev x (algebraMap R S r) :=
    over r h x
  have formula (x : P) (s : S) :
      ∑ i, C.ev x (a i) * C.ev x (transfer C (b i) s) = C.ev x s := by
    simp only [eval_transfer,Finset.mul_sum,map_mul,← mul_assoc]
    rw [Finset.sum_comm,Finset.sum_eq_single (0 : H)]
    · simp only [C.zero]
      rw [← Finset.sum_mul,(delta _ _ (fun _ => rfl)).1 rfl,one_mul]
    · intro h _ ne
      rw [← Finset.sum_mul,(delta _ _ (fun r => (orbit r h x).symm)).2
        (fun e => ne (C.free x ((C.separate e).symm.trans (C.zero x).symm))),zero_mul]
    · simp
  constructor
  · let i : S →ₗ[fixed C] (Fin n → fixed C) := LinearMap.pi (fun j => transfer C (b j))
    let l : (Fin n → fixed C) →ₗ[fixed C] S :=
      ∑ j, (LinearMap.proj j).smulRight (a j)
    apply Module.Projective.of_split i l
    apply LinearMap.ext
    intro s
    apply C.ext
    intro x
    change C.ev x (l (i s)) = C.ev x s
    simp only [l,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,i,
      LinearMap.pi_apply]
    rw [map_sum,← formula x s]
    apply Finset.sum_congr rfl
    intro j _
    change C.ev x ((transfer C (b j) s).val * a j) = _
    rw [map_mul,mul_comm]
  · intro x y
    constructor
    · intro h
      by_contra! bad
      have unit := formula y 1
      rw [map_one] at unit
      have adj : ∑ i, C.ev y (a i) * C.ev x (transfer C (b i) 1) = 1 := by
        conv_lhs => enter [2,i,2]; rw [h]
        exact unit
      simp only [eval_transfer,mul_one,Finset.mul_sum] at adj
      rw [Finset.sum_comm] at adj
      apply zero_ne_one (α := Ω)
      refine Eq.trans (Eq.symm (Finset.sum_eq_zero ?_)) adj
      intro k _
      apply (delta _ _ ?_).2
      · exact fun e => bad k (C.separate e).symm
      · intro r
        exact (h ⟨_,over r⟩).symm.trans (orbit r k x).symm
    · rintro ⟨k,rfl⟩ t
      exact (t.property k x).symm
#print axioms splitting
end Orbit

namespace Orbit
variable {K Ω S P : Type} [Field K] [Field Ω] [Algebra K Ω]
    {ι : Type} [Fintype ι]

def conjugates (K : Type) [Field K] [Algebra K Ω] (c : ι → Ω) :=
  Set.range (fun σ : Ω ≃ₐ[K] Ω => fun i => σ (c i))

theorem finite_conjugates [Algebra.IsIntegral K Ω] (c : ι → Ω) :
    (conjugates K c).Finite := by
  let V := IntermediateField.adjoin K (Set.range c)
  let _ : Finite (Set.range c) := Set.finite_range c |>.to_subtype
  let u (i : ι) : V := ⟨c i,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩
  let p := fun g : V →ₐ[K] Ω => fun i => g (u i)
  apply (Set.finite_range p).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.toAlgHom.comp V.val,rfl⟩

def permute (c : ι → Ω) (σ : Ω ≃ₐ[K] Ω) : conjugates K c ≃ conjugates K c where
  toFun v := ⟨fun i => σ (v.val i),by
    obtain ⟨τ,h⟩ := v.property
    exact ⟨τ.trans σ,by rw [← h]; rfl⟩⟩
  invFun v := ⟨fun i => σ.symm (v.val i),by
    obtain ⟨τ,h⟩ := v.property
    exact ⟨τ.trans σ.symm,by rw [← h]; rfl⟩⟩
  left_inv v := Subtype.ext (funext fun _ => σ.symm_apply_apply _)
  right_inv v := Subtype.ext (funext fun _ => σ.apply_symm_apply _)

/-- Descent for a regular function expressed as a finite sum of
scalar multiples. Only its values are assumed to be equivariant. -/
theorem regular_descent [IsGalois K Ω] [CharZero Ω]
    [CommRing S] [Algebra K S]
    (ev : P → S →+* Ω) (scal : ∀ x a, ev x (algebraMap K S a) = algebraMap K Ω a)
    (F : P → Ω) (equiv : ∀ (σ : Ω ≃ₐ[K] Ω) x, ∃ y, F y = σ (F x) ∧
      ∀ s, ev y s = σ (ev x s))
    (c : ι → Ω) (b : ι → S) (reg : ∀ x, F x = ∑ i, c i * ev x (b i)) :
    ∃ t : S, ∀ x, ev x t = F x := by
  classical
  let V := conjugates K c
  let _ : Fintype V := (finite_conjugates (K := K) c).fintype
  let _ : Nonempty V := ⟨⟨c,AlgEquiv.refl,rfl⟩⟩
  let n := Fintype.card V
  have nz : (n : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have fixed (i : ι) :
      (∑ v : V, v.val i) / (n : Ω) ∈ Set.range (algebraMap K Ω) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rw [map_div₀,map_natCast,map_sum]
    exact congrArg (fun z => z / (n : Ω))
      (Fintype.sum_equiv (permute c σ) _ (fun v => v.val i) (fun _ => rfl))
  choose d hd using fixed
  refine ⟨∑ i, algebraMap K S (d i) * b i,?_⟩
  intro x
  have he (v : V) : ∑ i, v.val i * ev x (b i) = F x := by
    obtain ⟨σ,e⟩ := v.property
    obtain ⟨y,fy,ey⟩ := equiv σ.symm x
    have h := reg y
    simp only [fy,ey] at h
    have s := congrArg σ h
    simp only [map_sum,map_mul,AlgEquiv.apply_symm_apply] at s
    rw [← e]
    exact s.symm
  simp only [map_sum,map_mul,scal,hd,div_mul_eq_mul_div,Finset.sum_mul]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_comm,← div_eq_mul_inv]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ nz

#print axioms regular_descent

theorem from_tensor [IsGalois K Ω] [CharZero Ω]
    [CommRing S] [Algebra K S]
    (ev : P → S →+* Ω) (scal : ∀ x a, ev x (algebraMap K S a) = algebraMap K Ω a)
    (F : P → Ω) (equiv : ∀ (σ : Ω ≃ₐ[K] Ω) x, ∃ y, F y = σ (F x) ∧
      ∀ s, ev y s = σ (ev x s))
    (e : P → (S ⊗[K] Ω) →+* Ω)
    (simp_tmul : ∀ x b c, e x (b ⊗ₜ[K] c) = ev x b * c)
    (a : S ⊗[K] Ω) (reg : ∀ x, F x = e x a) :
    ∃ t : S, ∀ x, ev x t = F x := by
  obtain ⟨n,b,c,eq⟩ := TensorProduct.exists_sum_tmul_eq a
  apply regular_descent ev scal F equiv c b
  intro x
  rw [reg,eq,map_sum]
  exact Finset.sum_congr rfl fun j _ => (simp_tmul x _ _).trans (mul_comm _ _)

#print axioms from_tensor
end Orbit

namespace Orbit
variable {K Ω S P H : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero Ω] [CommRing S] [Algebra K S] [AddCommGroup H] [Fintype H]

omit [AddCommGroup H] in
theorem regular_sum
    (ev : P → S →+* Ω) (scal : ∀ x a, ev x (algebraMap K S a) = algebraMap K Ω a)
    (move : H → P → P)
    (equiv : ∀ (σ : Ω ≃ₐ[K] Ω) x, ∃ y, (∀ s, ev y s = σ (ev x s)) ∧
      ∃ e : H ≃ H, ∀ h s, ev (move (e h) y) s = σ (ev (move h x) s))
    (e : P → (S ⊗[K] Ω) →+* Ω)
    (simp_tmul : ∀ x b c, e x (b ⊗ₜ[K] c) = ev x b * c)
    (translate : ∀ h s, ∃ a : S ⊗[K] Ω, ∀ x, ev (move h x) s = e x a) :
    ∀ s, ∃ t, ∀ x, ev x t = ∑ h : H, ev (move h x) s := by
  intro s
  choose a ha using fun h => translate h s
  apply from_tensor ev scal (fun x => ∑ h : H, ev (move h x) s) _ e simp_tmul (∑ h, a h)
  · intro x
    simp only [ha,map_sum]
  · intro σ x
    obtain ⟨y,hy,p,hp⟩ := equiv σ x
    refine ⟨y,?_,hy⟩
    rw [map_sum]
    exact (Fintype.sum_equiv p _ _ fun h => (hp h s).symm).symm

#print axioms regular_sum

omit [CharZero Ω] in
theorem flat (C : Chart S Ω P H)
    (R : Type) [CommRing R] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (over : ∀ r, algebraMap R S r ∈ fixed C) :
    (fixed C).subtype.Flat := by
  have := (splitting C R over).1
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (fixed C) S)

#print axioms flat
end Orbit
end Coleman
end
