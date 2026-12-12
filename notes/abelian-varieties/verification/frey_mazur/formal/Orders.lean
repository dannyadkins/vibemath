import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
/-!
# Finiteness of idempotent orbits

We use a sup norm in an arbitrary integral basis. Finite transition tables
classify the annihilators of shortest vectors of saturated right ideals.
Packing bounds the index needed for additive division. The trace pairing
turns this division into a quasi-inverse in the ring itself. Induction on
rank and a final reduction modulo a fixed integer give conjugacy.

`from_dual` is the main statement. The trace denominator is obtained by
Cramer's rule in `Coleman.idempotent_finiteness` in Transfer.lean.
-/

set_option autoImplicit false
noncomputable section
namespace Coleman.Orders
open Module
variable {R : Type} [Ring R] {n : ℕ} (b : Basis (Fin n) ℤ R)
/-- Supremum of integral coordinates in a fixed basis. -/
def ht (x : R) : ℕ := Finset.univ.sup fun i => (b.coord i x).natAbs

theorem ht_le {x : R} {d : ℕ} : ht b x ≤ d ↔ ∀ i, |b.coord i x| ≤ (d : ℤ) := by
  simp only [ht, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i => by rw [← Int.natCast_natAbs]; omega

theorem coord_le (x : R) (i : Fin n) : |b.coord i x| ≤ (ht b x : ℤ) :=
  (ht_le b).mp le_rfl i

@[simp] theorem ht_zero : ht b 0 = 0 := by simp [ht]

theorem ht_pos {x : R} (h : x ≠ 0) : 0 < ht b x := by
  by_contra! hle
  apply h
  apply b.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  change b.coord i x = 0
  have := abs_le.mp ((ht_le b).mp hle i)
  omega

theorem ext_coord {x y : R} (h : ∀ i, b.coord i x = b.coord i y) : x = y := by
  apply b.repr.injective
  ext i
  exact h i

theorem sub_le (x y : R) : ht b (x - y) ≤ ht b x + ht b y := by
  apply (ht_le b).mpr
  intro i
  rw [map_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (coord_le b x i) (coord_le b y i))

theorem smul_le {x : R} {k d : ℕ} (hk : 0 < k)
    (h : ht b (k • x) ≤ k * d) : ht b x ≤ d := by
  apply (ht_le b).mpr
  intro i
  have hi := (ht_le b).mp h i
  rw [map_nsmul,nsmul_eq_mul,abs_mul, Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg k)] at hi
  exact le_of_mul_le_mul_left hi (by exact_mod_cast hk)

theorem linear_bound (f : R →+ R) (x : R) (c : ℕ) (h : ∀ j, ht b (f (b j)) ≤ c) :
    ht b (f x) ≤ n * (ht b x * c) := by
  apply (ht_le b).mpr
  intro i
  conv => lhs; rw [← b.sum_repr x]
  simp only [map_sum,map_zsmul]
  rw [Nat.cast_mul,Nat.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, ((ht b x : ℤ) * c) := by
      apply Finset.sum_le_sum
      intro j _
      rw [zsmul_eq_mul,Int.cast_id,abs_mul]
      exact mul_le_mul (coord_le b x j) ((ht_le b).mp (h j) i) (abs_nonneg _) (by omega)
    _ = _ := by simp

/-- The same constant bounds right multiplication for every ideal. -/
theorem exists_constant :
    ∃ C : ℕ, ∀ x y : R, ht b (x*y) ≤ C * ht b x * ht b y := by
  let u := fun i => Finset.univ.sup fun j => ht b (b i * b j)
  let c := Finset.univ.sup u
  have hc (i j) : ht b (b i * b j) ≤ c :=
    le_trans (show ht b (b i * b j) ≤ u i from Finset.le_sup (f := fun j => ht b (b i * b j))
      (Finset.mem_univ j)) (Finset.le_sup (f := u) (Finset.mem_univ i))
  refine ⟨n*n*c, fun x y => ?_⟩
  have h (j) : ht b (x * b j) ≤ n * (ht b x * c) :=
    linear_bound b (AddMonoidHom.mulRight (b j)) x c (fun i => hc i j)
  calc
    _ ≤ n * (ht b y * (n * (ht b x * c))) :=
      linear_bound b (AddMonoidHom.mulLeft x) y _ h
    _ = _ := by ring

/-- Divide coordinates simultaneously, with remainder strictly below k. -/
theorem divide (x : R) (k : ℕ) (hk : 0 < k) :
    ∃ q : R, ht b (x - k • q) < k ∧
      ∀ i, b.coord i q = b.coord i x / k := by
  let q := ∑ i, (b.coord i x / (k : ℤ)) • b i
  have hq (i) : b.coord i q = b.coord i x / (k : ℤ) := by
    simp only [q,map_sum,map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    simp
  refine ⟨q,?_,hq⟩
  suffices ht b (x - k • q) ≤ k-1 by omega
  apply (ht_le b).mpr
  intro i
  rw [map_sub,map_nsmul,nsmul_eq_mul,hq]
  have := Int.emod_add_mul_ediv (b.coord i x) (k : ℤ)
  have := Int.emod_nonneg (b.coord i x) (by omega : (k : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (b.coord i x) (by omega : 0 < (k : ℤ))
  rw [abs_le]
  omega

abbrev Digit := {d : R // ht b d ≤ 1}
abbrev Box (C : ℕ) := {z : ℤ // z ∈ Finset.Icc (-(C : ℤ)) (C : ℤ)}
abbrev State (n C : ℕ) := Fin n → Box C

instance digitFinite : Finite (Digit b) := by
  let enc : Digit b → State n 1 := fun d i =>
    ⟨b.coord i d.val, Finset.mem_Icc.mpr (abs_le.mp ((ht_le b).mp d.property i))⟩
  exact Finite.of_injective enc fun x y h => Subtype.ext (ext_coord b fun i =>
    congrArg Subtype.val (congrFun h i))

/-- A point in the ball of radius Cm is labelled by its box of side m. -/
def label (C m : ℕ) (x : R) : State n C := fun i =>
  let q := b.coord i x / (m : ℤ)
  if h : q ∈ Finset.Icc (-(C : ℤ)) (C : ℤ) then ⟨q,h⟩ else ⟨0,by simp⟩

theorem label_val {C m : ℕ} (hm : 0 < m) {x : R} (hx : ht b x ≤ C*m) (i : Fin n) :
    (label b C m x i).val = b.coord i x / (m : ℤ) := by
  have h := abs_le.mp ((ht_le b).mp hx i)
  rw [Nat.cast_mul] at h
  have mp : 0 < (m : ℤ) := by omega
  have hn : b.coord i x / (m : ℤ) ∈ Finset.Icc (-(C : ℤ)) (C : ℤ) := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Int.le_ediv_iff_mul_le mp).mpr (by rw [neg_mul]; exact h.1)
    · apply Int.le_of_mul_le_mul_right _ mp
      exact (Int.ediv_mul_le _ (by omega)).trans h.2
  simp only [label,dite_eq_left hn]

theorem label_zero (C m : ℕ) : label b C m 0 = fun _ => ⟨0,by simp⟩ := by
  funext i
  apply Subtype.ext
  simp [label]

theorem box_close {C m : ℕ} (hm : 0 < m) {x y : R}
    (hx : ht b x ≤ C*m) (hy : ht b y ≤ C*m)
    (same : label b C m x = label b C m y) : ht b (x-y) < m := by
  suffices ht b (x-y) ≤ m-1 by omega
  apply (ht_le b).mpr
  intro i
  rw [map_sub]
  have hp : 0 < (m : ℤ) := by omega
  have h := congrArg Subtype.val (congrFun same i)
  rw [label_val b hm hx, label_val b hm hy] at h
  have ex := Int.emod_add_mul_ediv (b.coord i x) (m : ℤ)
  rw [h] at ex
  have ey := Int.emod_add_mul_ediv (b.coord i y) (m : ℤ)
  have n1 := Int.emod_nonneg (b.coord i x) hp.ne'
  have n2 := Int.emod_nonneg (b.coord i y) hp.ne'
  have l1 := Int.emod_lt_of_pos (b.coord i x) hp
  have l2 := Int.emod_lt_of_pos (b.coord i y) hp
  rw [abs_le]
  omega

def Bound (C : ℕ) := ∀ x y : R, ht b (x*y) ≤ C * ht b x * ht b y

def Tiny (x : R) : Prop := ∀ r, x*r ≠ 0 → ht b x ≤ ht b (x*r)

def Small (C : ℕ) (x r : R) : Prop := ht b (x*r) ≤ C * ht b x

def key (C : ℕ) (x r : R) : State n C := label b C (ht b x) (x*r)

theorem key_inj {x s t : R} {C : ℕ} (minimal : Tiny b x)
    (hs : Small b C x s) (ht' : Small b C x t) (he : key b C x s = key b C x t) :
    x*s = x*t := by
  by_cases nz : x = 0
  · simp [nz]
  by_contra ne
  have lt := box_close b (ht_pos b nz) hs ht' he
  rw [← mul_sub] at lt
  exact lt.not_ge (minimal (s-t) (by rw [mul_sub]; exact sub_ne_zero.mpr ne))

abbrev Arrows (C : ℕ) := Set (State n C × Digit b × State n C)

/-- Record only transitions whose initial and final products lie inside
the bounded box. An accepting path need never leave that box. -/
def transitions (C : ℕ) (x : R) : Arrows b C :=
  {t | ∃ q : R, Small b C x q ∧ Small b C x (2 • q + t.2.1.val) ∧
    key b C x q = t.1 ∧ key b C x (2 • q + t.2.1.val) = t.2.2}

theorem step_small {C : ℕ} (bd : Bound b C) {x q : R} (d : Digit b)
    (h : Small b C x (2 • q + d.val)) : Small b C x q := by
  have hd : ht b (x*d.val) ≤ C * ht b x := by
    simpa using (bd x d.val).trans (Nat.mul_le_mul_left _ d.property)
  apply smul_le b (by decide : 0 < 2)
  have hq := (sub_le b (x*(2 • q + d.val)) (x*d.val)).trans (Nat.add_le_add h hd)
  rw [mul_add,add_sub_cancel_right,mul_smul_comm,← two_mul] at hq
  exact hq

theorem binary_step (r : R) (nz : r ≠ 0) :
    ∃ (q : R) (d : Digit b), ht b q < ht b r ∧ r = 2 • q + d.val := by
  by_cases h : ht b r ≤ 1
  · exact ⟨0,⟨r,h⟩,by simpa using ht_pos b nz,by simp⟩
  obtain ⟨q,hq,eq⟩ := divide b r 2 (by decide)
  refine ⟨q, ⟨r - 2 • q,by omega⟩,?_,by exact (add_sub_cancel _ _).symm⟩
  suffices ht b q ≤ ht b r - 1 by omega
  apply (ht_le b).mpr
  intro i
  rw [eq]
  have hi := abs_le.mp (coord_le b r i)
  rw [abs_le]
  omega

theorem small_transfer {C : ℕ} (bd : Bound b C) {x y : R} (hy : Tiny b y)
    (he : transitions b C x = transitions b C y) (r : R) (hr : Small b C x r) :
    Small b C y r ∧ key b C y r = key b C x r := by
  induction r using (measure (ht b)).wf.induction with
  | h r ih =>
    by_cases nz : r = 0
    · simp [nz,Small,key,label_zero]
    obtain ⟨q,d,lt,rfl⟩ := binary_step b r nz
    have hq := step_small b bd d hr
    obtain ⟨hyq,eq⟩ := ih q lt hq
    have mem : (key b C x q,d,key b C x (2 • q + d.val)) ∈ transitions b C y := by
      rw [← he]
      exact ⟨q,hq,hr,rfl,rfl⟩
    obtain ⟨s,hs,hout,hk,ho⟩ := mem
    have same : y*s = y*q := key_inj b hy hs hyq (hk.trans eq.symm)
    change Small b C y (2 • s + d.val) at hout
    change key b C y (2 • s + d.val) = key b C x (2 • q + d.val) at ho
    have step : y * (2 • s + d.val) = y * (2 • q + d.val) := by
      rw [mul_add,mul_smul_comm,same,mul_add,mul_smul_comm]
    unfold Small at hout ⊢
    unfold key at ho ⊢
    rw [step] at ho hout
    exact ⟨hout,ho⟩

theorem same_annihilator {C : ℕ} (bd : Bound b C) {x y : R} (hy : Tiny b y)
    (he : transitions b C x = transitions b C y) (r : R) (hr : x*r = 0) : y*r = 0 := by
  obtain ⟨sm,eq⟩ := small_transfer b bd hy he r (by simp [Small,hr])
  have h0 : Small b C y 0 := by simp [Small]
  have hkey : key b C y r = key b C y 0 := by rw [eq]; simp [key,hr,label_zero]
  exact (key_inj b hy sm h0 hkey).trans (mul_zero _)

#print axioms same_annihilator

/-- Every element in the saturation of xR has height at least that of x,
apart from zero. The property is inherited from a saturated ambient ideal. -/
def Shortest (x : R) : Prop :=
  ∀ (a : R) (k : ℕ), 0 < k → (∃ t, k • a = x*t) → a ≠ 0 → ht b x ≤ ht b a

theorem Shortest.tiny {b : Basis (Fin n) ℤ R} {x : R} (s : Shortest b x) : Tiny b x :=
  fun t => s _ 1 (by decide) ⟨t,one_smul _ _⟩

def cap (n C : ℕ) := Nat.factorial (Fintype.card (State n C))

theorem cap_pos (n C : ℕ) : 0 < cap n C := Nat.factorial_pos _

/-- Uniform exponent for the saturation quotient. Reduce coefficients of
the first multiples of a and find two reduced representatives in one box. -/
theorem saturation {C : ℕ} (bd : Bound b C) {x : R} (sh : Shortest b x)
    (a : R) (k : ℕ) (hk : 0 < k) (t : R) (eq : k • a = x*t) :
    ∃ y, cap n C • a = x*y := by
  by_cases nz : x = 0
  · rw [nz,zero_mul] at eq
    have ha : a = 0 := by
      apply b.forall_coord_eq_zero_iff.mp
      intro i
      have e := congrArg (b.coord i) eq
      rw [map_nsmul,map_zero,nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by omega)
    exact ⟨0,by rw [ha,smul_zero,mul_zero]⟩
  let N := Fintype.card (State n C)
  choose q hq _ using fun i : Fin (N+1) => divide b (i.val • t) k hk
  let u := fun i : Fin (N+1) => i.val • a - x*q i
  have rel (i) : k • u i = x * (i.val • t - k • q i) := by
    dsimp only [u]
    rw [smul_sub,smul_comm k,eq,mul_sub,mul_smul_comm,mul_smul_comm]
  have small (i) : ht b (u i) ≤ C * ht b x := by
    apply smul_le b hk
    rw [rel, Nat.mul_comm k]
    exact (bd _ _).trans (Nat.mul_le_mul_left _ (hq i).le)
  let f := fun i => label b C (ht b x) (u i)
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
  have same : u i = u j := by
    by_contra h
    apply (box_close b (ht_pos b nz) (small i) (small j) he).not_ge
    exact sh _ k hk ⟨_, by rw [smul_sub,rel,rel,← mul_sub]⟩ (sub_ne_zero.mpr h)
  suffices step : ∀ i j : Fin (N+1), i < j → u i = u j →
      ∃ y, cap n C • a = x*y by
    rcases lt_or_gt_of_ne ne with h|h
    · exact step i j h same
    · exact step j i h same.symm
  intro i j hij hu
  change i.val < j.val at hij
  have ed : (j.val - i.val) • a = x*(q j - q i) := by
    rw [sub_nsmul _ hij.le, ← sub_eq_add_neg, mul_sub]
    dsimp only [u] at hu
    exact sub_eq_sub_iff_sub_eq_sub.mp hu.symm
  have div : j.val-i.val ∣ cap n C :=
    Nat.dvd_factorial (by omega) (show j.val-i.val ≤ N by omega)
  obtain ⟨c,hc⟩ := div
  exact ⟨c • (q j - q i), by rw [hc,mul_comm,mul_smul,ed,mul_smul_comm]⟩

#print axioms saturation

private theorem sat_basis {F : ℕ} {x : R}
    (sat : ∀ (a : R) (k : ℕ), 0 < k → ∀ t : R, k • a = x*t → ∃ y, F • a = x*y)
    (u : R) (m : ℤ) (ne : m ≠ 0) (hm : m • u ∈ LinearMap.range (LinearMap.mulLeft ℤ x)) :
    ∃ y, x*y = F • u := by
  have mem : m.natAbs • u ∈ LinearMap.range (LinearMap.mulLeft ℤ x) := by
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases abs_choice m with h|h
    · rwa [h]
    · rw [h,neg_smul]
      exact Submodule.neg_mem _ hm
  obtain ⟨t,ht⟩ := mem
  obtain ⟨y,hy⟩ := sat u _ (Int.natAbs_pos.mpr ne) t ht.symm
  exact ⟨y,hy.symm⟩

private theorem maps_on_basis {F : ℕ} {x : R}
    (L : Submodule ℤ R) {k : ℕ} (A : Basis (Fin k) ℤ L)
    (v : R →ₗ[ℤ] R) (eq : ∀ i, x * v (A i).val = F • (A i).val) :
    ∀ z ∈ L, x * v z = F • z := by
  have h : (LinearMap.mulLeft ℤ x).comp (v.comp L.subtype) = F • L.subtype :=
    A.ext eq
  exact fun z hz => DFunLike.congr_fun h ⟨z,hz⟩

private theorem additive_inverse_aux {F : ℕ} {x : R}
    (sat : ∀ (a : R) (k : ℕ), 0 < k → ∀ t : R, k • a = x*t → ∃ y, F • a = x*y)
    {k : ℕ} (B : Basis (Fin n) ℤ R)
    (A : Basis (Fin k) ℤ (LinearMap.range (LinearMap.mulLeft ℤ x)))
    (f : Fin k ↪ Fin n) (a : Fin k → ℤ)
    (diag : ∀ j, (A j).val = a j • B (f j)) :
    ∃ v : R →ₗ[ℤ] R, ∀ r, x * v (x*r) = F • (x*r) := by
  classical
  have pre (j) : ∃ y, x*y = F • B (f j) := by
    apply sat_basis sat _ (a j)
    · intro hz
      apply A.ne_zero j
      apply Subtype.ext
      exact (diag j).trans (by rw [hz,zero_smul]; rfl)
    · rw [← diag]
      exact (A j).property
  choose u hu using pre
  let y : Fin n → R := Function.extend f u (fun _ => 0)
  let v := B.constr ℤ y
  have hv (i) : x * v (A i).val = F • (A i).val := by
    rw [diag,map_smul,mul_smul_comm,smul_comm F]
    have hi : v (B (f i)) = u i :=
      (B.constr_basis ℤ y (f i)).trans (f.injective.extend_apply u _ i)
    rw [hi,hu]
  exact ⟨v, fun r => maps_on_basis _ A v hv _ ⟨r,rfl⟩⟩

/-- Invert multiplication by x on its image, up to the saturation
exponent. No equivariance of this additive inverse is required. -/
theorem additive_inverse (b : Basis (Fin n) ℤ R) {F : ℕ} {x : R}
    (sat : ∀ (a : R) (k : ℕ), 0 < k → ∀ t : R, k • a = x*t → ∃ y, F • a = x*y) :
    ∃ v : R →ₗ[ℤ] R, ∀ r, x * v (x*r) = F • (x*r) := by
  let sn := (Submodule.smithNormalForm b (LinearMap.range (LinearMap.mulLeft ℤ x))).2
  exact additive_inverse_aux sat sn.bM sn.bN sn.f sn.a sn.snf

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- Split the kernel of a matrix on its integral domain lattice. -/
theorem matrix_projection {d : ℕ} (A : Mat d) :
    ∃ P : Mat d, A*P=A ∧ ∀ B : Mat d, A*B=0 → P*B=0 := by
  let f := Matrix.toLin' A
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := g.comp f.rangeRestrict
  have fp : f.comp p = f := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict v))
  refine ⟨Matrix.toLin'.symm p, Matrix.toLin'.injective ?_, fun B h => Matrix.toLin'.injective ?_⟩
  · rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply]
    exact fp
  · have h' := congrArg Matrix.toLin' h
    rw [Matrix.toLin'_mul,map_zero] at h'
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, map_zero]
    apply LinearMap.ext
    intro v
    change g (f.rangeRestrict (Matrix.toLin' B v)) = 0
    have hv : f.rangeRestrict (Matrix.toLin' B v) = 0 := Subtype.ext (DFunLike.congr_fun h' v)
    rw [hv,map_zero]

def ordinary {d : ℕ} (ρ : R →+* Mat d) : R →+ ℤ :=
  (Matrix.traceAddMonoidHom (Fin d) ℤ).comp ρ.toAddMonoidHom

def Perfect (T : R →+ ℤ) : Prop := ∀ w, (∀ z, T (w*z) = 0) → w = 0
def Dual (T : R →+ ℤ) (D : ℕ) : Prop :=
  ∀ L : R →+ ℤ, ∃ w, ∀ z, T (w*z) = D • L z

/-- An additive inverse on the cyclic ideal becomes a quasi-inverse inside
the ring. The bound is independent of both the ideal and its generator. -/
theorem ring_inverse {d D F : ℕ} (ρ : R →+* Mat d)
    (sep : Perfect (ordinary ρ)) (dual : Dual (ordinary ρ) D) (x : R)
    (v : R →ₗ[ℤ] R) (hv : ∀ r, x * v (x*r) = F • (x*r)) :
    ∃ w : R, x*w*x = (D*F) • x := by
  obtain ⟨P,eq,kill⟩ := matrix_projection (ρ x)
  let T := ordinary ρ
  let L : R →+ ℤ := (Matrix.traceAddMonoidHom (Fin d) ℤ).comp
      ((AddMonoidHom.mulLeft P).comp ρ.toAddMonoidHom)
  have cyc (u v : R) : T (u*v) = T (v*u) := by
    change (ρ (u*v)).trace = (ρ (v*u)).trace
    rw [map_mul ρ,map_mul ρ,Matrix.trace_mul_comm]
  have agree (r) : L (v (x*r)) = F • L r := by
    have h : ρ x * ρ (v (x*r) - F • r) = 0 := by
      rw [← map_mul ρ,mul_sub,mul_smul_comm,hv,sub_self,map_zero]
    have k : L (v (x*r) - F • r) = 0 := by
      change (P * ρ (v (x*r) - F • r)).trace = 0
      rw [kill _ h,Matrix.trace_zero]
    rwa [map_sub,map_nsmul,sub_eq_zero] at k
  have key (z) : L (z*x) = T (x*z) := by
    change (P * ρ (z*x)).trace = (ρ (x*z)).trace
    rw [map_mul ρ,map_mul ρ,← mul_assoc,Matrix.trace_mul_comm (P*ρ z),← mul_assoc,eq]
  obtain ⟨w,hw⟩ := dual (L.comp v.toAddMonoidHom)
  refine ⟨w,sub_eq_zero.mp (sep _ fun z => ?_)⟩
  change T ((x*w*x - (D*F) • x)*z) = 0
  rw [sub_mul,map_sub,smul_mul_assoc,map_nsmul, mul_assoc x w x,
      mul_assoc x (w*x) z,cyc x, mul_assoc w x z,mul_assoc w (x*z) x,mul_assoc x z x]
  change ordinary ρ (w * (x * (z*x))) - (D*F) • T (x*z) = 0
  rw [hw]
  change D • L (v (x*(z*x))) - (D*F) • T (x*z) = 0
  rw [agree,key,mul_smul,sub_self]

#print axioms additive_inverse
#print axioms ring_inverse

/-- A saturated right ideal, expressed in the integral lattice of the ring. -/
structure Good (L : Submodule ℤ R) : Prop where
  right : ∀ x ∈ L, ∀ r : R, x*r ∈ L
  sat : ∀ (x : R) (k : ℕ), 0 < k → k • x ∈ L → x ∈ L

def rest (L : Submodule ℤ R) (x w : R) :=
  L ⊓ LinearMap.ker (LinearMap.mulLeft ℤ (x*w))

theorem mem_rest {L : Submodule ℤ R} {x w a : R} :
    a ∈ rest L x w ↔ a ∈ L ∧ x * (w*a) = 0 := by
  change (a ∈ L ∧ x*w*a = 0) ↔ _
  rw [mul_assoc]

theorem unscale [Module.Free ℤ R] {x : R} {k : ℕ} (hk : 0 < k) (hz : k • x = 0) : x = 0 := by
  rw [← natCast_zsmul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by omega)

theorem rest_good [Module.Free ℤ R] {L : Submodule ℤ R} (h : Good L) (x w : R) : Good (rest L x w) where
  right a ha r := by
    obtain ⟨hl,hz⟩ := mem_rest.mp ha
    exact mem_rest.mpr ⟨h.right a hl r,by rw [← mul_assoc w,← mul_assoc x,hz,zero_mul]⟩
  sat a k hk ha := by
    obtain ⟨hl,hz⟩ := mem_rest.mp ha
    rw [mul_smul_comm,mul_smul_comm] at hz
    exact mem_rest.mpr ⟨h.sat a k hk hl, unscale hk hz⟩

theorem choose_shortest {L : Submodule ℤ R} (h : Good L) :
    ∃ x ∈ L, Shortest b x ∧ (x = 0 → L = ⊥) := by
  classical
  by_cases hz : L = ⊥
  · exact ⟨0,L.zero_mem,fun _ _ _ _ _ => by simp,fun _ => hz⟩
  have ex : ∃ m, ∃ a ∈ L, a ≠ 0 ∧ ht b a = m := by
    obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    exact ⟨_,a,ha,ne,rfl⟩
  obtain ⟨x,hx,ne,he⟩ := Nat.find_spec ex
  refine ⟨x,hx,?_,fun e => (ne e).elim⟩
  rintro a k hk ⟨t,eq⟩ ha
  rw [he]
  exact Nat.find_min' ex ⟨a,h.sat a k hk (by rw [eq]; exact h.right x hx t),ha,rfl⟩

theorem rank_drop [Module.Free ℤ R] [Module.Finite ℤ R] {L : Submodule ℤ R} {x w : R} {D : ℕ}
    (hx : x ∈ L) (nz : x ≠ 0) (hD : 0 < D) (inv : x*w*x = D • x) :
    finrank ℤ (rest L x w) < finrank ℤ L := by
  let v : L := ⟨x,hx⟩
  let inc : rest L x w →ₗ[ℤ] L := Submodule.inclusion inf_le_left
  let f : (rest L x w) × ℤ →ₗ[ℤ] L :=
    inc.coprod ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨y,m⟩ he
    have eq : y.val + m • x = 0 := congrArg Subtype.val he
    have ee := congrArg (fun z : R => x*w*z) eq
    change x*w*(y.val + m • x) = x*w*0 at ee
    have hy : x*w*y.val = 0 := y.property.2
    rw [mul_add,hy,zero_add,mul_smul_comm,inv,mul_zero] at ee
    have hm : m = 0 := (smul_eq_zero.mp ee).resolve_right (fun e => nz (unscale hD e))
    rw [hm,zero_smul,add_zero] at eq
    exact Prod.ext (Subtype.ext eq) hm
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_self] at h
  exact h

def Carries (L M : Submodule ℤ R) (D : ℕ) (a c : R) :=
  ∀ z ∈ L, a*z ∈ M ∧ c*(a*z) = D • z

def Linked (L M : Submodule ℤ R) (D : ℕ) :=
  ∃ a c, Carries L M D a c ∧ Carries M L D c a

def glue (D s : ℕ) (x w y a : R) := s • (y*w) + a*((D : R) - x*w)

theorem glue_apply (D s : ℕ) (x w y a z : R) :
    glue D s x w y a * z = s • (y*(w*z)) + a*(D • z - x*(w*z)) := by
  unfold glue
  rw [add_mul,smul_mul_assoc,mul_assoc,mul_assoc a,sub_mul,mul_assoc x,nsmul_eq_mul D]

theorem residual_mem {L : Submodule ℤ R} (h : Good L) {D : ℕ} {x w : R}
    (hx : x ∈ L) (inv : x*w*x = D • x) {z : R} (hz : z ∈ L) :
    D • z - x*(w*z) ∈ rest L x w := by
  refine mem_rest.mpr ⟨L.sub_mem (L.nsmul_mem hz _) (h.right x hx _),?_⟩
  rw [mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,← mul_assoc x w (x * _),
      ← mul_assoc (x*w) x _,inv,smul_mul_assoc,sub_self]

theorem carries_glue {L M : Submodule ℤ R} (hL : Good L) (hM : Good M)
    {D E s t : ℕ} (st : t*s = E) {x w y v a c : R}
    (hx : x ∈ L) (hy : y ∈ M) (ix : x*w*x = D • x) (iy : y*v*y = D • y)
    (ker : ∀ r, y*r = 0 → x*r = 0)
    (link : Carries (rest L x w) (rest M y v) E a c) :
    Carries L M (E*D*D) (glue D s x w y a) (glue D t y v x c) := by
  intro z hz
  let r := D • z - x*(w*z)
  obtain ⟨hm,hc⟩ := link r (residual_mem hL hx ix hz)
  obtain ⟨hm',hz'⟩ := mem_rest.mp hm
  rw [glue_apply]
  refine ⟨M.add_mem (M.nsmul_mem (hM.right y hy _) _) hm', ?_⟩
  have split (q : R) : y*(v*(y*q)) = D • (y*q) := by
    rw [← mul_assoc y,← mul_assoc,iy,smul_mul_assoc]
  have lift (q : R) : x*(v*(y*q)) = D • (x*q) := by
    have := ker (v*(y*q) - D • q) (by rw [mul_sub,split,mul_smul_comm,sub_self])
    rwa [mul_sub,mul_smul_comm,sub_eq_zero] at this
  have hz'' : x*(v*(a*r)) = 0 := ker _ hz'
  change glue D t y v x c * (s • (y * (w*z)) + a*r) = _
  rw [glue_apply,mul_add v,mul_add x,mul_add y,mul_smul_comm s v,mul_smul_comm s x,
    mul_smul_comm s y,hz'',hz',add_zero,add_zero,lift,split,smul_add D,smul_comm D s,
    add_sub_cancel_left,mul_smul_comm, hc, ← mul_smul t s,st]
  rw [smul_comm D E r,← smul_add,← smul_add]
  dsimp only [r]
  rw [add_sub_cancel, mul_smul, mul_smul]

#print axioms carries_glue

/-- A finite colouring of all the ideals in a family. A single positive
integer works for pairs of the same colour, even as the ideals vary. -/
def Coloured {I : Type} (L : I → Submodule ℤ R) :=
  ∃ (D : ℕ) (U : Type) (_ : Finite U) (f : I → U),
    0 < D ∧ ∀ i j, f i = f j → Linked (L i) (L j) D

theorem colour [Module.Free ℤ R] [Module.Finite ℤ R] {C D : ℕ} (bd : Bound b C)
    (pos : 0 < D) (split : ∀ x, Shortest b x → ∃ w, x*w*x = D • x)
    {I : Type} (k : ℕ) (L : I → Submodule ℤ R)
    (good : ∀ i, Good (L i)) (rank : ∀ i, finrank ℤ (L i) ≤ k) : Coloured L := by
  classical
  induction k generalizing L with
  | zero =>
    have trivial (i) (x : R) (hx : x ∈ L i) : x = 0 := by
      have sub : Subsingleton (L i) :=
        Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero (rank i))
      exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : L i) 0)
    refine ⟨1,Unit,inferInstance,fun _ => (),by decide,?_⟩
    intro i j _
    exact ⟨0,0,fun z hz => by simp [trivial i z hz],fun z hz => by simp [trivial j z hz]⟩
  | succ k ih =>
    choose x hx sh zero using fun i => choose_shortest b (good i)
    choose w inv using fun i => split (x i) (sh i)
    let K := fun i => rest (L i) (x i) (w i)
    have lower (i) : finrank ℤ (K i) ≤ k := by
      by_cases h : x i = 0
      · have hb : K i = ⊥ := by simp [K,rest,zero i h]
        rw [hb,finrank_bot]
        exact Nat.zero_le _
      have lt := rank_drop (hx i) h pos (inv i)
      exact Nat.le_of_lt_succ (lt.trans_le (rank i))
    obtain ⟨E,U,finite,c,pe,link⟩ :=
      ih K (fun i => rest_good (good i) _ _) lower
    refine ⟨E*D*D,U × Arrows b C,inferInstance,
      fun i => (c i, transitions b C (x i)),Nat.mul_pos (Nat.mul_pos pe pos) pos,?_⟩
    intro i j he
    obtain ⟨a,h,forward,back⟩ := link i j (congrArg Prod.fst he)
    have eq : transitions b C (x i) = transitions b C (x j) := congrArg Prod.snd he
    exact ⟨glue D 1 (x i) (w i) (x j) a,glue D E (x j) (w j) (x i) h,
      carries_glue (good i) (good j) (mul_one E) (hx i) (hx j) (inv i) (inv j)
        (same_annihilator b bd (sh i).tiny eq.symm) forward,
      carries_glue (good j) (good i) (one_mul E) (hx j) (hx i) (inv j) (inv i)
        (same_annihilator b bd (sh j).tiny eq) back⟩

#print axioms colour

/-- For an idempotent e this is the right ideal eR. -/
def fixed (e : R) := LinearMap.ker (LinearMap.mulLeft ℤ e - LinearMap.id)

theorem mem_fixed {e a : R} : a ∈ fixed e ↔ e*a = a := by
  change e*a - a = 0 ↔ _
  exact sub_eq_zero

theorem good_fixed [Module.Free ℤ R] (e : R) : Good (fixed e) where
  right a h r := mem_fixed.mpr (by rw [← mul_assoc,mem_fixed.mp h])
  sat a k hk h := by
    apply mem_fixed.mpr
    apply sub_eq_zero.mp
    apply unscale hk
    rw [smul_sub,← mul_smul_comm,mem_fixed.mp h,sub_self]

abbrev Idem (R : Type) [Ring R] := {e : R // e*e = e}

def complement (e : Idem R) : Idem R :=
  ⟨1-e.val,by rw [mul_sub,mul_one,sub_mul,one_mul,e.property,sub_self,sub_zero]⟩

def patch (e a c : R) := a*e + c*(1-e)

/-- Patch maps on the two summands of the regular module. -/
theorem patch_pair {e f : R} {D : ℕ} {a a' c c' : R}
    (he : e*e=e)
    (h : Carries (fixed e) (fixed f) D a a')
    (k : Carries (fixed (1-e)) (fixed (1-f)) D c c') :
    patch f a' c' * patch e a c = (D : R) ∧ patch e a c * e = f * patch e a c := by
  have hl := h e (mem_fixed.mpr he)
  have hr := k (1-e) (mem_fixed.mpr (complement (⟨e,he⟩ : Idem R)).property)
  have left := mem_fixed.mp hl.1
  have right := mem_fixed.mp hr.1
  have lz : (1-f)*(a*e) = 0 := by rw [sub_mul,one_mul,left,sub_self]
  have rz : f*(c*(1-e)) = 0 := by
    rw [sub_mul,one_mul] at right
    exact sub_eq_self.mp right
  constructor
  · unfold patch
    rw [add_mul,mul_assoc,mul_assoc c',mul_add f,mul_add (1-f),left,lz,rz,add_zero,zero_add,
      right,hl.2,hr.2,← smul_add,add_sub_cancel,nsmul_eq_mul,mul_one]
  · unfold patch
    rw [add_mul,mul_assoc,mul_assoc c,he,sub_mul,one_mul,he,sub_self,mul_zero,
        mul_add,left,rz]

structure Bridge (e f : R) (D : ℕ) (a b : R) : Prop where
  back : b*a = D
  forth : a*b = D
  move : a*e = f*a
  inv : b*f = e*b

theorem bridges [Module.Free ℤ R] [Module.Finite ℤ R]
    {C D : ℕ} (bd : Bound b C) (pos : 0 < D)
    (split : ∀ x, Shortest b x → ∃ w, x*w*x = D • x) :
    ∃ (N : ℕ) (U : Type) (_ : Finite U) (f : Idem R → U),
    0 < N ∧ ∀ i j, f i = f j → ∃ a c, Bridge i.val j.val N a c := by
  obtain ⟨N,U,fin,col,p,h⟩ := colour b bd pos split (finrank ℤ R)
    (fun i : Idem R => fixed i.val) (fun _ => good_fixed _) (fun _ => Submodule.finrank_le _)
  refine ⟨N,U × U,inferInstance,fun i => (col i,col (complement i)),p,?_⟩
  intro i j eq
  obtain ⟨a,a',ha,ha'⟩ := h i j (congrArg Prod.fst eq)
  obtain ⟨c,c',hc,hc'⟩ := h (complement i) (complement j) (congrArg Prod.snd eq)
  have fwd := patch_pair i.property ha hc
  have bwd := patch_pair j.property ha' hc'
  exact ⟨_,_,fwd.1,bwd.1,fwd.2,bwd.2⟩

def residue (N : ℕ) (a : R) (i : Fin n) : ZMod N := b.coord i a

theorem mod_sub {N : ℕ} {x y : R} (h : residue b N x = residue b N y) :
    ∃ z : R, x-y = N • z := by
  choose v hv using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub
      (b.coord i y) (b.coord i x) N).mp (congrFun h.symm i)
  refine ⟨∑ i, v i • b i, ?_⟩
  conv => lhs; rw [← b.sum_repr (x-y)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change b.coord i (x-y) • b i = _
  rw [map_sub,hv,mul_smul,natCast_zsmul]

theorem cancel_nat [Module.Free ℤ R] {x y : R} {N : ℕ} (p : 0 < N)
    (h : N • x = N • y) : x = y :=
  sub_eq_zero.mp (unscale p (by rw [smul_sub,h,sub_self]))

theorem divide_bridge {y z a b' : R} {N : ℕ}
    (eq : z*b' = N) (hd : a-b' = N • y) :
    z*a = N • (1+z*y) := by
  have hx : a = b' + N • y := by rw [← hd,add_sub_cancel]
  rw [hx,mul_add,eq,mul_smul_comm,smul_add,nsmul_eq_mul N (1:R),mul_one]

theorem inverse_bridge [Module.Free ℤ R] {N : ℕ} (p : 0 < N)
    {a b' c d u v : R} (ab : a*b' = N) (dc : d*c = N)
    (hu : d*a = N • u) (hv : b'*c = N • v) :
    u*v = 1 := by
  apply cancel_nat p
  apply cancel_nat p
  rw [← smul_mul_assoc, ← mul_smul_comm, ← hu, ← hv, ← mul_assoc, mul_assoc d a,
    ab,(Nat.cast_commute N d).symm.eq,← nsmul_eq_mul,smul_mul_assoc,dc,nsmul_eq_mul N (1:R),mul_one]

theorem conjugate {e f u v : R} (uv : u*v=1) (vu : v*u=1) (move : u*e=f*u) :
    ∃ σ : R ≃+* R, σ e = f := by
  have left (x : R) : v*(u*x*v)*u=x := by
    rw [← mul_assoc,← mul_assoc v u,vu,one_mul,mul_assoc,vu,mul_one]
  have right (x : R) : u*(v*x*u)*v=x := by
    rw [← mul_assoc,← mul_assoc u v,uv,one_mul,mul_assoc,uv,mul_one]
  let σ : R ≃+* R :=
    { toFun := fun x => u*x*v
      invFun := fun x => v*x*u
      left_inv := left
      right_inv := right
      map_mul' := by
        intro x y
        rw [← mul_assoc (u*x*v) (u*y), ← mul_assoc (u*x*v) u, mul_assoc (u*x) v u,
          vu,mul_one, mul_assoc u x y]
      map_add' := by intro x y; rw [mul_add,add_mul] }
  exact ⟨σ,show u*e*v=f by rw [move,mul_assoc,uv,mul_one]⟩

theorem bridge_to_orbit [Module.Free ℤ R] {N : ℕ} (p : 0 < N)
    {e f g a a' c c' : R} (i : Bridge e g N a a') (j : Bridge f g N c c')
    (h : residue b N a = residue b N c) : ∃ σ : R ≃+* R, σ e = f := by
  obtain ⟨y,hy⟩ := mod_sub b h
  obtain ⟨z,hz⟩ := mod_sub b h.symm
  have hu := divide_bridge j.back hy
  have hv := divide_bridge i.back hz
  apply conjugate (inverse_bridge p i.forth j.back hu hv)
    (inverse_bridge p j.forth i.back hv hu)
  apply cancel_nat p
  rw [← smul_mul_assoc, ← mul_smul_comm, ← hu, mul_assoc, i.move, ← mul_assoc c',
    j.inv, mul_assoc]

#print axioms bridges
#print axioms bridge_to_orbit

def Orbits (R : Type) [Ring R] : Prop :=
  ∃ s : Set R, s.Finite ∧ ∀ e : R, e*e=e → ∃ σ : R ≃+* R, σ e ∈ s

/-- Refine the finite list of colours by the residue of a map to a fixed
representative. Equal residues make the rational comparison integral. -/
theorem finite_orbits [Module.Free ℤ R] [Module.Finite ℤ R]
    {C D : ℕ} (bd : Bound b C) (pos : 0 < D)
    (split : ∀ x, Shortest b x → ∃ w, x*w*x = D • x) : Orbits R := by
  classical
  obtain ⟨N,U,fu,f,p,move⟩ := bridges b bd pos split
  let _ : NeZero N := ⟨p.ne'⟩
  choose g hg using fun u : Set.range f => u.property
  let idx : Idem R → Set.range f := fun i => ⟨f i,i,rfl⟩
  choose a c link using fun i => move i (g (idx i)) (hg (idx i)).symm
  let code := fun i => (idx i,residue b N (a i))
  choose rep hrep using fun j : Set.range code => j.property
  refine ⟨Set.range (fun j => (rep j).val),Set.finite_range _,?_⟩
  intro e he
  let i : Idem R := ⟨e,he⟩
  let j : Set.range code := ⟨code i,i,rfl⟩
  have same : code i = code (rep j) := (hrep j).symm
  have hc : idx i = idx (rep j) := congrArg Prod.fst same
  have hj := link (rep j)
  rw [← hc] at hj
  obtain ⟨σ,hσ⟩ := bridge_to_orbit b p (link i) hj (congrArg Prod.snd same)
  exact ⟨σ,j,hσ.symm⟩

theorem from_dual {d D : ℕ} [Module.Free ℤ R] [Module.Finite ℤ R]
    (ρ : R →+* Mat d) (sep : Perfect (ordinary ρ)) (pos : 0 < D)
    (dual : Dual (ordinary ρ) D) : Orbits R := by
  let b := Module.finBasis ℤ R
  obtain ⟨C,bd⟩ := exists_constant b
  refine finite_orbits b (C:=C) bd (Nat.mul_pos pos (cap_pos (finrank ℤ R) C)) ?_
  intro x sh
  obtain ⟨v,hv⟩ := additive_inverse b (saturation b bd sh)
  exact ring_inverse ρ sep dual x v hv

#print axioms finite_orbits
#print axioms from_dual
end Coleman.Orders
end
