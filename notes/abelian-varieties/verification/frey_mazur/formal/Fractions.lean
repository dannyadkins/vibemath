import frey_mazur.formal.Sampling

set_option autoImplicit false
noncomputable section
namespace Coleman.Fractions
open Grid Sampling Filter Topology
variable {g d : ℕ} {Y : Type} [TopologicalSpace Y] {p : V g → Y}
    {U : Set Y} {w : Fin (g+1) → Y → ℂ}

def eval (c : Coeff g d) (w : Fin (g+1) → Y → ℂ) (y : Y) : ℂ :=
  ∑ α, c α * ∏ j, (w j y) ^ (α j).val

def Dependent (g : ℕ) (U : Set Y) (w : Fin (g+1) → Y → ℂ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : Coeff g d, c ≠ 0 ∧ ∀ y ∈ U, eval c w y = 0

structure Local (p : V g → Y) (U : Set Y) (w : Fin (g+1) → Y → ℂ) where
  W : Set Y
  op : IsOpen W
  a : Fin (g+1) → Y → ℂ
  b : Y → ℂ
  num : ∀ j x, p x ∈ W → DifferentiableAt ℂ (a j ∘ p) x
  den : ∀ x, p x ∈ W → DifferentiableAt ℂ (b ∘ p) x
  freq : ∀ x, p x ∈ W → ∃ᶠ z in 𝓝 x, b (p z) ≠ 0
  values : ∀ y ∈ W, b y ≠ 0 → y ∈ U ∧ ∀ j, a j y = b y * w j y

def Local.cleared (F : Local p U w) (c : Coeff g d) (y : Y) : ℂ :=
  F.b y ^ ((g+1)*d) * eval c w y

theorem identity (F : Local p U w) (c : Coeff g d) (y : Y) (hy : y ∈ F.W) :
    F.cleared c y =
      ∑ α, c α * ∏ j, F.b y ^ (d - (α j).val) * F.a j y ^ (α j).val := by
  classical
  unfold Local.cleared eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [mul_left_comm]
  congr 1
  have h : F.b y ^ ((g+1)*d) = ∏ _j : Fin (g+1), F.b y ^ d := by
    simp [← pow_mul,Nat.mul_comm]
  rw [h,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hz : F.b y = 0
  · have lt := (α j).isLt
    simp [hz,zero_pow (by omega : d ≠ 0),zero_pow (by omega : d - (α j).val ≠ 0)]
  rw [(F.values y hy hz).2 j,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (α j).isLt.le]

private theorem product {ι : Type} [Fintype ι] {f : ι → V g → ℂ} {x : V g}
    (h : ∀ j, DifferentiableAt ℂ (f j) x) :
    DifferentiableAt ℂ (fun z => ∏ j, f j z) x := by
  classical
  exact (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => (h j).hasFDerivAt).differentiableAt

theorem smooth (F : Local p U w) (c : Coeff g d) (hp : Continuous p) (x : V g)
    (hx : p x ∈ F.W) : DifferentiableAt ℂ (F.cleared c ∘ p) x := by
  let f := fun z : V g =>
    ∑ α, c α * ∏ j, F.b (p z) ^ (d - (α j).val) * F.a j (p z) ^ (α j).val
  have h : DifferentiableAt ℂ f x := by
    apply DifferentiableAt.fun_sum
    intro α _
    apply DifferentiableAt.const_mul
    apply product
    intro j
    exact ((F.den x hx).pow _).mul ((F.num j x hx).pow _)
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (F.op.mem_nhds hx)] with z hz
  exact identity F c (p z) hz

theorem cont (c : Coeff g d) {y : Y} (h : ∀ j, ContinuousAt (w j) y) :
    ContinuousAt (eval c w) y := by unfold eval;fun_prop

#print axioms identity
#print axioms smooth
#print axioms cont
end Coleman.Fractions
end
