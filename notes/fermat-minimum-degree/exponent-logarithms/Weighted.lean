import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatWeighted

variable {K : Type*} [Field K]

/-- The only possible power sum for the long pairs comes from the
coefficient with exponent P-z. -/
theorem extract (P d z h : ℕ) (hz : 0 < z) (hd : z < d)
    (hp : d < P) (hh : h ≤ 2*P-d) (div : P ∣ h+z) :
    h = P-z := by
  obtain ⟨m, hm⟩ := div
  have le : m ≤ 1 := by
    by_contra! gt
    have b := Nat.mul_le_mul_left P (show 2 ≤ m by omega)
    omega
  have one : m = 1 := by
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h, mul_zero] at hm
      omega
    · omega
  rw [one, mul_one] at hm
  omega

/-- The three rational coefficients after collecting terms in (13). -/
theorem collect (g j t i : K) (two : (2:K) ≠ 0) (hj : j ≠ 0)
    (ht : t ≠ 0) (sum : t = g+j) :
    1/2 - (t-2*g)/(2*t) = g/t ∧
    (j-2*i)/(2*j) - (t-2*(g+i))/(2*t) = g*(j-i)/(j*t) ∧
    (t-2*i)/(2*t) - (j-2*i)/(2*j) = g*i/(j*t) := by
  subst t
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- Swapping the order of a pair changes the sign of the wedge. -/
theorem wedge (a b c d r s x y : K) :
    (a*r+b*x)*(d*s) - (c*r+d*x)*(b*s) +
    (a*s)*(d*r+c*y) - (c*s)*(b*r+a*y) =
      2*r*s*(a*d-b*c) := by ring

variable {V W B : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup B]
    [Module K V] [Module K W] [Module K B]
    [FiniteDimensional K V] [FiniteDimensional K W]

/-- A rank test on a matrix with auxiliary columns. Only the
projection of the kernel to the multiplicity coordinates matters. -/
theorem orbit (A : (V × W) →ₗ[K] B) (D : W →ₗ[K] B)
    (cols : ∀ w, D w = A (0,w))
    (rank : Module.finrank K A.range + 1 = Module.finrank K V + Module.finrank K D.range)
    (l : V × W) (hl : A l = 0) (nz : l.1 ≠ 0)
    (x : V × W) (hx : A x = 0) : ∃ a : K, x.1 = a • l.1 := by
  have dim : Module.finrank K (K × D.ker) = Module.finrank K A.ker := by
    have h := A.finrank_range_add_finrank_ker
    have h' := D.finrank_range_add_finrank_ker
    rw [Module.finrank_prod] at h
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  let f : K × D.ker →ₗ[K] V × W :=
    { toFun := fun u => u.1 • l + (0,u.2.1)
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add,Submodule.coe_add,add_smul]
        rw [add_add_add_comm (a.1 • l) (0, (a.2 : W))]
        simp
      map_smul' := by
        intro a b
        simp [smul_add,smul_smul] }
  have mem (u : K × D.ker) : f u ∈ A.ker := by
    change A (u.1 • l + (0,u.2.1)) = 0
    rw [map_add, map_smul, hl, smul_zero, zero_add, ← cols]
    exact u.2.property
  let F := f.codRestrict A.ker mem
  have inj : Function.Injective F := by
    intro u v he
    have h : u.1 • l + (0,u.2.1) = v.1 • l + (0,v.2.1) :=
      congrArg Subtype.val he
    have e := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, add_zero] at e
    have ha := sub_eq_zero.mp ((smul_eq_zero.mp
      (show (u.1 - v.1) • l.1 = 0 by rw [sub_smul,e,sub_self])).resolve_right nz)
    rw [ha] at h
    exact Prod.ext ha (Subtype.ext (congrArg Prod.snd (add_left_cancel h)))
  obtain ⟨u, hu⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
      (⟨x,hx⟩ : A.ker)
  have h : u.1 • l + (0,u.2.1) = x := congrArg Subtype.val hu
  exact ⟨u.1, by rw [← h]; simp⟩

#print axioms extract
#print axioms collect
#print axioms wedge
#print axioms orbit
end FermatWeighted
