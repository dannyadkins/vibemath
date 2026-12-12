import frey_mazur.formal.Transfer
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# From uniform prime selection to residual trace tests

A short rational basis of the small span works directly. No choice of
an integral basis of the saturated short order is required.
-/
set_option autoImplicit false
noncomputable section
namespace Coleman.Local
open Module Matrix TraceTest
variable {R X J : Type} [Ring R] [AddCommGroup X] [Module ℚ X]
variable (e : R →+ X) (h : R → ℕ) (T : R →+ ℤ)

/-- Integral data about the ordinary trace and Rosati adjunction. -/
structure Positive (e : R →+ X) (h : R → ℕ) (T : R →+ ℤ) (star : R →+ R) : Prop where
  inj : Function.Injective e
  cyclic : ∀ x y, T (x*y) = T (y*x)
  pos : ∀ x, x ≠ 0 → 0 < T (x * star x)
  stable : ∀ x, h (star x) = h x
  cs : ∀ b x y, h x ≤ b → h y ≤ b → |T (x*y)| ≤ (b : ℤ)
  submul : ∀ x y, h (x*y) ≤ h x * h y

variable {star : R →+ R} {b r : ℕ}

omit [Module ℚ X] in
theorem separates (H : Positive e h T star) : Separates T := by
  intro x hz
  by_contra nz
  exact (H.pos x nz).ne' (hz _)

theorem detect_at (ι : R →+ X) (inj : Function.Injective ι) (a : J → R)
    (L : R →+ ℤ)
    (hz : ∀ j, L (a j) = 0) (x : R) (mem : ι x ∈ Submodule.span ℚ (Set.range (ι ∘ a))) : L x = 0 := by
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
  obtain ⟨n,hn,z,hz',he⟩ := aux (ι x) mem
  have h := inj (he.trans (map_zsmul ι n x).symm)
  rw [h, map_zsmul, zsmul_eq_mul, Int.cast_id] at hz'
  exact (mul_eq_zero.mp hz').resolve_left hn

variable [Fintype J] [DecidableEq J]

structure Short (e : R →+ X) (h : R → ℕ) (b : ℕ) (a : J → R) : Prop where
  short : ∀ i, h (a i) ≤ b
  span : Submodule.span ℚ (Set.range (e ∘ a)) = small e h b
  li : LinearIndependent ℚ (e ∘ a)

theorem select [FiniteDimensional ℚ X] (b : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (a : J → R), Short e h b a := by
  classical
  obtain ⟨u,hu,hs,li⟩ := exists_linearIndependent ℚ (ball e h b)
  let _ : Fintype u := li.set_finite_of_isNoetherian.fintype
  choose a ha hea using (fun i : u => hu i.property)
  have he : e ∘ a = (Subtype.val : u → X) := funext hea
  exact ⟨u,inferInstance,inferInstance,a,ha,by rw [he,Subtype.range_coe,hs]; rfl,
    he.symm ▸ li⟩

variable {a : J → R}

omit [DecidableEq J] in
theorem residual_rank [FiniteDimensional ℚ X]
    (s : Short e h b a) (proper : small e h b ≠ ⊤) :
    Fintype.card J < finrank ℚ X := by
  have rank := Submodule.finrank_lt proper
  rw [← s.span,finrank_span_eq_card s.li] at rank
  exact rank

omit [Fintype J] [DecidableEq J] in
theorem orth_zero (H : Positive e h T star) (s : Short e h b a)
    (x : R) (hx : e x ∈ small e h b)
    (orth : ∀ j, T (x * a j) = 0) : x = 0 := by
  have test (y) (hy : e y ∈ small e h b) : T (x*y) = 0 :=
    detect_at e H.inj a (T.comp (AddMonoidHom.mulLeft x)) orth y (s.span.symm ▸ hy)
  by_contra nz
  apply (H.pos x nz).ne'
  refine detect_at e H.inj a ((T.comp (AddMonoidHom.mulLeft x)).comp star) ?_
    x (s.span.symm ▸ hx)
  intro j
  exact test _ (Submodule.subset_span ⟨star (a j), (H.stable _).trans_le (s.short j), rfl⟩)

theorem nonsingular (H : Positive e h T star) (s : Short e h b a) :
    (traceMatrix T a).det ≠ 0 := by
  intro singular
  obtain ⟨v,nv,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let w := ∑ i, v i • a i
  have coords : e w = ∑ i, (v i : ℚ) • (e ∘ a) i := by
    simp only [w,map_sum,map_zsmul,Function.comp_apply,Int.cast_smul_eq_zsmul]
  have mem : e w ∈ small e h b := by
    rw [coords,← s.span]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hw : w = 0 := by
    refine orth_zero e h T H s w mem ?_
    intro j
    have hj := congrFun hv j
    simp only [w, Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    simpa only [mulVec, dotProduct, traceMatrix, of_apply, Pi.zero_apply, mul_comm] using hj
  rw [hw,map_zero] at coords
  apply nv
  funext i
  have hi := Fintype.linearIndependent_iff.mp s.li (fun j => (v j : ℚ)) coords.symm i
  exact_mod_cast hi

theorem coordinates (H : Positive e h T star) (s : Short e h b a)
    (x : R) (hx : e x ∈ small e h b) :
    ∃ c : J → ℤ, (traceMatrix T a).det • x = ∑ i, c i • a i := by
  let M := traceMatrix T a
  let u := fun j => T (x * a j)
  let c := M.cramer u
  refine ⟨c,sub_eq_zero.mp (orth_zero e h T H s _ ?_ ?_)⟩
  · rw [map_sub,map_zsmul,map_sum]
    apply Submodule.sub_mem _ ((small e h b).toAddSubgroup.zsmul_mem hx _)
    apply Submodule.sum_mem
    intro i _
    rw [map_zsmul]
    exact (small e h b).toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨a i,s.short i,rfl⟩) _
  · intro j
    rw [sub_mul,map_sub,sub_eq_zero,smul_mul_assoc,map_zsmul]
    have hrow := congrFun (Matrix.mulVec_cramer M u) j
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_zsmul]
    simp only [zsmul_eq_mul,Int.cast_id]
    simpa only [M,u,c,mulVec,dotProduct,traceMatrix,of_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm] using hrow.symm

#print axioms nonsingular
#print axioms coordinates
/-- Integral Cramer representative for a functional on the short subspace.
Its definition uses an arbitrary integral rational basis. -/
def rep (a : J → R) (L : R →+ ℤ) : R :=
  ∑ i, ((traceMatrix T a).cramer (fun j => L (a j)) i) • a i

theorem rep_mem (s : Short e h b a) (L : R →+ ℤ) : e (rep T a L) ∈ small e h b := by
  unfold rep
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul]
  exact (small e h b).toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨a i,s.short i,rfl⟩) _

theorem rep_pair (H : Positive e h T star) (s : Short e h b a) (L : R →+ ℤ)
    (x : R) (hx : e x ∈ small e h b) :
    T (rep T a L * x) = (traceMatrix T a).det * L x := by
  let d := (traceMatrix T a).det
  let F := T.comp (AddMonoidHom.mulLeft (rep T a L)) - d • L
  have hz (j : J) : F (a j) = 0 := by
    change T (rep T a L * a j) - d • L (a j) = 0
    rw [sub_eq_zero]
    have hj := congrFun (Matrix.mulVec_cramer (traceMatrix T a) (fun i => L (a i))) j
    simp only [rep,Finset.sum_mul,smul_mul_assoc,map_sum,map_zsmul]
    simp only [zsmul_eq_mul,Int.cast_id]
    simpa only [d,mulVec,dotProduct,traceMatrix,of_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
      using hj
  have he := detect_at e H.inj a F hz x (s.span.symm ▸ hx)
  change T (rep T a L * x) - d • L x = 0 at he
  rw [zsmul_eq_mul,Int.cast_id] at he
  exact sub_eq_zero.mp he

theorem rep_intertwines (H : Positive e h T star) (s : Short e h b a)
    (closed : ∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b)
    (L : R →+ ℤ) (x : R) (hx : h x ≤ b) :
    rep T a (L.comp (AddMonoidHom.mulRight x)) = x * rep T a L := by
  refine sub_eq_zero.mp (orth_zero e h T H s _ ?_ ?_)
  · rw [map_sub]
    apply (small e h b).sub_mem (rep_mem e h T s _)
    unfold rep
    rw [Finset.mul_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [mul_smul_comm,map_zsmul]
    exact (small e h b).toAddSubgroup.zsmul_mem (closed x _ hx (s.short i)) _
  · intro j
    have mem : e (a j) ∈ small e h b := Submodule.subset_span ⟨a j,s.short j,rfl⟩
    rw [sub_mul,map_sub,rep_pair e h T H s _ _ mem,mul_assoc,H.cyclic x,mul_assoc,
      rep_pair e h T H s L _ (closed _ x (s.short j) hx)]
    exact sub_self _

#print axioms rep_intertwines


section Residue
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable (ρ : R →+* Module.End (ZMod p) V)
  (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)

/-- Multiplication by the Gram determinant clears all denominators.
Reducing it as a unit gives the whole image of the integral points
of the small rational space, including the identity and adjoints. -/
theorem reduction_span (H : Positive e h T star) (s : Short e h b a)
    (unit : ((traceMatrix T a).det : ZMod p) ≠ 0) (x : R) (hx : e x ∈ small e h b) :
    ρ x ∈ Submodule.span (ZMod p) (Set.range (ρ ∘ a)) := by
  obtain ⟨c,hc⟩ := coordinates e h T H s x hx
  have eq := congrArg ρ hc
  simp only [map_zsmul,map_sum,← Int.cast_smul_eq_zsmul (ZMod p)] at eq
  let L := Submodule.span (ZMod p) (Set.range (ρ ∘ a))
  have mem : ((traceMatrix T a).det : ZMod p) • ρ x ∈ L := by
    rw [eq]
    exact L.sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  simpa only [inv_smul_smul₀ unit] using L.smul_mem (((traceMatrix T a).det : ZMod p)⁻¹) mem

omit [Module ℚ X] in
theorem reduction_gram (H : Positive e h T star)
    (compat : ∀ x, τ (ρ x) = (T x : ZMod p)) :
    (gram τ (ρ ∘ a)).det = ((traceMatrix T a).det : ZMod p) := by
  let f := Int.castRingHom (ZMod p)
  have eq : gram τ (ρ ∘ a) = (traceMatrix T a).map f := by
    ext i j
    change τ (ρ (a i) * ρ (a j)) = (T (a j * a i) : ZMod p)
    rw [← map_mul,compat,H.cyclic]
  rw [eq]
  exact (f.map_det (traceMatrix T a)).symm

theorem reduction_adj (H : Positive e h T star) (s : Short e h b a)
    (unit : ((traceMatrix T a).det : ZMod p) ≠ 0)
    (f g : Module.End (ZMod p) V) (adj : ∀ x, τ (g * ρ x) = τ (f * ρ (star x)))
    (orth : ∀ j, τ (f * (ρ ∘ a) j) = 0) :
    ∀ j, τ (g * (ρ ∘ a) j) = 0 := by
  intro j
  rw [Function.comp_apply,adj]
  have mem := reduction_span e h T ρ H s unit (star (a j))
    (Submodule.subset_span ⟨star (a j), (H.stable _).trans_le (s.short j),rfl⟩)
  generalize ρ (star (a j)) = y at mem ⊢
  induction mem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact orth i
  | zero => rw [mul_zero,map_zero]
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

theorem reduction_rank {k : ℕ}
    (B : Basis (Fin k) ℤ R) (kill : ∀ x, ρ x = 0 → ∃ y, x = p • y)
    (E : Submodule (ZMod p) (Module.End (ZMod p) V)) [FiniteDimensional (ZMod p) E]
    (sub : ∀ x, ρ x ∈ E) : k ≤ finrank (ZMod p) E := by
  let v : Fin k → E := fun j => ⟨ρ (B j),sub _⟩
  have li : LinearIndependent (ZMod p) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    let x := ∑ j, (c j).val • B j
    have zero : ρ x = 0 := by
      have h := congrArg E.subtype eq
      rw [map_sum,map_zero] at h
      unfold x
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
      rw [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,map_smul]
      rfl
    obtain ⟨y,hy⟩ := kill x zero
    have hi : B.coord i x = (c i).val := by
      simp only [x,map_sum,map_nsmul]
      simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    rw [hy,map_nsmul,nsmul_eq_mul] at hi
    have cast := congrArg (Int.castRingHom (ZMod p)) hi
    simpa using cast.symm
  simpa using li.fintype_card_le_finrank

#print axioms reduction_span
#print axioms reduction_gram
#print axioms reduction_adj
#print axioms reduction_rank
end Residue

def lower (r b u : ℕ) := max (u + 1) (denominator r b)
noncomputable def prime (r b u : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_gt_modEq_one (lower r b u) (by decide : 4 ≠ 0))

theorem prime_spec (r b u : ℕ) : (prime r b u).Prime ∧ lower r b u < prime r b u ∧
    prime r b u ≡ 1 [MOD 4] :=
  Classical.choose_spec (Nat.exists_prime_gt_modEq_one (lower r b u) (by decide : 4 ≠ 0))

theorem invertible [FiniteDimensional ℚ X] (H : Positive e h T star)
    (s : Short e h b a) (dim : finrank ℚ X ≤ r)
    {p u : ℕ} (hp : lower r b u < p) : ((traceMatrix T a).det : ZMod p) ≠ 0 := by
  have div := gram_dvd T a r b (s.li.fintype_card_le_finrank.trans dim)
    (fun i j => H.cs _ _ _ (s.short i) (s.short j)) (nonsingular e h T H s)
  intro hz
  have kill := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have le : p ≤ denominator r b := Nat.le_of_dvd (Nat.factorial_pos _)
    (Int.natCast_dvd_natCast.mp (dvd_trans kill div))
  exact (not_le.mpr hp) (le.trans (le_max_right _ _))

#print axioms invertible
section Test
variable {Λ : Type} [AddCommGroup Λ] (σ : R →+* Module.End ℤ Λ)

/-- Pair the orbit of a vector with an integral coordinate. -/
def functional (ℓ : Λ →+ ℤ) (z : Λ) : R →+ ℤ where
  toFun x := ℓ (σ x z)
  map_zero' := by rw [map_zero]; exact map_zero _
  map_add' x y := by rw [map_add]; exact map_add _ _ _

def testMap (a : J → R) (ℓ : Λ →+ ℤ) (v : Λ) : Λ →+ Λ where
  toFun z := σ (rep T a (functional σ ℓ z)) v
  map_zero' := by
    have hz : (fun i => functional σ ℓ 0 (a i)) = (0 : J → ℤ) := by
      funext i
      change ℓ (σ (a i) 0) = 0
      rw [map_zero,map_zero]
    unfold rep
    rw [hz,map_zero]
    simp
  map_add' z t := by
    have he : (fun i => functional σ ℓ (z+t) (a i)) =
        (fun i => functional σ ℓ z (a i)) + (fun i => functional σ ℓ t (a i)) := by
      funext i
      change ℓ (σ (a i) (z+t)) = ℓ (σ (a i) z) + ℓ (σ (a i) t)
      rw [map_add,map_add]
    unfold rep
    rw [he,map_add]
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add,LinearMap.add_apply]

theorem test_commutes (H : Positive e h T star) (s : Short e h b a)
    (closed : ∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b)
    (ℓ : Λ →+ ℤ) (v z : Λ) (x : R) (hx : h x ≤ b) :
    testMap T σ a ℓ v (σ x z) = σ x (testMap T σ a ℓ v z) := by
  have he : functional σ ℓ (σ x z) = (functional σ ℓ z).comp (AddMonoidHom.mulRight x) := by
    ext q
    change ℓ (σ q (σ x z)) = ℓ (σ (q*x) z)
    rw [map_mul]; rfl
  change σ (rep T a (functional σ ℓ (σ x z))) v = _
  rw [he,rep_intertwines e h T H s closed _ x hx,map_mul]
  rfl

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  (ρ : R →+* Module.End (ZMod p) V) (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)

theorem cramer_cast (M : Matrix J J ℤ) (z : J → ℤ) (i : J) :
    (M.cramer z i : ZMod p) =
    (M.map (Int.castRingHom (ZMod p))).cramer (fun j => (z j : ZMod p)) i := by
  let f := Int.castRingHom (ZMod p)
  rw [Matrix.cramer_apply,Matrix.cramer_apply]
  change f (M.updateCol i z).det = ((M.map f).updateCol i (f ∘ z)).det
  rw [← Matrix.map_updateCol]
  exact f.map_det _

omit [Module ℚ X] in
theorem test_reduces (H : Positive e h T star)
    (compat : ∀ x, τ (ρ x) = (T x : ZMod p))
    (red : Λ →+ V) (act : ∀ x z, red (σ x z) = ρ x (red z))
    (ℓ : Λ →+ ℤ) (φ : V →ₗ[ZMod p] ZMod p) (coord : ∀ z, φ (red z) = (ℓ z : ZMod p))
    (v z : Λ) :
    red (testMap T σ a ℓ v z) = probe τ (ρ ∘ a) φ (red z) (red v) := by
  have matrix : gram τ (ρ ∘ a) = (traceMatrix T a).map (Int.castRingHom (ZMod p)) := by
    ext i j
    change τ (ρ (a i) * ρ (a j)) = (T (a j * a i) : ZMod p)
    rw [← map_mul,compat,H.cyclic]
  have input : (fun j => φ ((ρ ∘ a) j (red z))) =
      fun j => (functional σ ℓ z (a j) : ZMod p) := by
    funext i
    rw [Function.comp_apply,← act,coord]
    rfl
  change red (σ (rep T a (functional σ ℓ z)) v) = _
  rw [act]
  unfold rep probe
  rw [map_sum,matrix,input]
  apply congrArg (fun f : Module.End (ZMod p) V => f (red v))
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod p),cramer_cast]
  rfl

#print axioms test_commutes
#print axioms test_reduces
end Test
section Axes
variable {p : ℕ} [Fact p.Prime] {V I W : Type} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module ℝ W]
    (ρ : R →+* Module.End (ZMod p) V) (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)
    (φ : I → V →ₗ[ZMod p] ZMod p)
    (ambient : AddSubgroup W) (red : W → Quad V)
    (block : Fin 16 → X →+ Module.End ℝ W)

/-- The scaled lattice basis is a real basis. Hence every additive map
on the lattice has an extension to the real vector space. -/
theorem extend_lattice {Λ : Type} [AddCommGroup Λ] {d : ℕ}
    (pack : (Fin 4 → Λ) →+ W)
    (A : Basis (Fin d) ℤ (Fin 4 → Λ)) (C : Basis (Fin d) ℝ W)
    (agree : ∀ i, pack (A i) = C i)
    (F : Λ →+ Λ) : ∃ u : Module.End ℝ W, ∀ z, u (pack z) = pack (F ∘ z) := by
  let y := fun i => pack (F ∘ (A i))
  let u := C.constr ℝ y
  let v : (Fin 4 → Λ) →+ (Fin 4 → Λ) :=
    { toFun := fun z => F ∘ z
      map_zero' := by funext i; exact map_zero _
      map_add' := by intro z t; funext i; exact map_add _ _ _ }
  have eq : (u.toAddMonoidHom.comp pack).toIntLinearMap = (pack.comp v).toIntLinearMap := by
    apply A.ext
    intro i
    change u (pack (A i)) = pack (F ∘ A i)
    rw [agree]
    exact C.constr_basis ℝ y i
  exact ⟨u,fun z => DFunLike.congr_fun eq z⟩

#print axioms extend_lattice

/-- Coordinates of the fourfold product. pack uses the scaled lattice
p⁻¹T on each axis. The change of basis mix occurs only after reduction. -/
inductive Axes (e : R →+ X) (ρ : R →+* Module.End (ZMod p) V)
    (φ : I → V →ₗ[ZMod p] ZMod p) (ambient : AddSubgroup W) (red : W → Quad V)
    (block : Fin 16 → X →+ Module.End ℝ W) : Prop where
  | make (Λ : Type) (_ : AddCommGroup Λ) (σ : R →+* Module.End ℤ Λ)
    (π : Λ →+ V) (surj : Function.Surjective π) (act : ∀ x z, π (σ x z) = ρ x (π z))
    (coords : ∀ i, ∃ ℓ : Λ →+ ℤ, ∀ z, φ i (π z) = (ℓ z : ZMod p))
    (pack : (Fin 4 → Λ) →+ W) (image : ∀ x, x ∈ ambient ↔ ∃ z, pack z = x)
    (d : ℕ) (A : Basis (Fin d) ℤ (Fin 4 → Λ)) (C : Basis (Fin d) ℝ W)
    (agree : ∀ i, pack (A i) = C i)
    (src dst : Fin 16 → Fin 4)
    (insert : ∀ k x z, block k (e x) (pack z) =
      pack (fun j => if j = dst k then σ x (z (src k)) else 0))
    (mix : (Fin 4 → V) → Quad V)
    (mixed : ∀ z, red (pack z) = mix (π ∘ z))
    (natural : ∀ (c : Module.End (ZMod p) V) z, mix (c ∘ z) =
      ((c (mix z).1.1,c (mix z).1.2),(c (mix z).2.1,c (mix z).2.2))) :
    Axes e ρ φ ambient red block

def linProbe (b : J → Module.End (ZMod p) V) (i : I) (v : V) :
    Module.End (ZMod p) V where
  toFun x := probe τ b (φ i) x v
  map_add' x y := by
    have he : (fun j => φ i (b j (x+y))) =
        (fun j => φ i (b j x)) + (fun j => φ i (b j y)) := by
      funext j
      rw [map_add,map_add,Pi.add_apply]
    unfold probe
    rw [he,map_add]
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,LinearMap.add_apply]
  map_smul' c x := by
    have he : (fun j => φ i (b j (c • x))) = c • (fun j => φ i (b j x)) := by
      funext j
      rw [map_smul,map_smul,Pi.smul_apply]
    unfold probe
    rw [he,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,LinearMap.smul_apply,
      RingHom.id_apply]

theorem construct_tests (H : Positive e h T star) (s : Short e h b a)
    (closed : ∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b)
    (compat : ∀ x, τ (ρ x) = (T x : ZMod p))
    (spans : Submodule.span ℝ (ambient : Set W) = ⊤)
    (axes : Axes e ρ φ ambient red block) :
    ∃ test : I → V → Module.End ℝ W,
      (∀ i v x, x ∈ ambient → test i v x ∈ ambient) ∧
      (∀ i v x, x ∈ ambient → red (test i v x) = checkVec τ (ρ ∘ a) φ i v (red x)) ∧
      ∀ i v k x, h x ≤ b → test i v * block k (e x) = block k (e x) * test i v := by
  classical
  obtain ⟨Λ,add,σ,π,surj,act,coords,pack,image,d,A,C,agree,src,dst,insert,mix,mixed,natural⟩ := axes
  choose ℓ coord using coords
  choose w hw using surj
  let F := fun i v => testMap T σ a (ℓ i) (w v)
  choose u hu using fun i v => extend_lattice pack A C agree (F i v)
  refine ⟨u,?_,?_,?_⟩
  · intro i v x hx
    obtain ⟨z,rfl⟩ := (image _).mp hx
    exact (image _).mpr ⟨_,(hu i v z).symm⟩
  · intro i v x hx
    obtain ⟨z,rfl⟩ := (image _).mp hx
    let c := linProbe τ φ (ρ ∘ a) i v
    have he : π ∘ (F i v ∘ z) = c ∘ (π ∘ z) := by
      funext j
      have hq := test_reduces (a := a) e h T σ ρ τ H compat π act (ℓ i) (φ i) (coord i) (w v) (z j)
      rw [hw] at hq
      exact hq
    rw [hu,mixed,mixed,he,natural]
    rfl
  · intro i v k x hx
    apply LinearMap.ext
    intro y
    have mem : y ∈ Submodule.span ℝ (ambient : Set W) := by rw [spans]; trivial
    induction mem using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨z,rfl⟩ := (image _).mp ht
      change u i v (block k (e x) (pack z)) = block k (e x) (u i v (pack z))
      rw [insert,hu,hu,insert]
      apply congrArg pack
      funext j
      simp only [Function.comp_apply]
      split_ifs
      · exact test_commutes e h T σ H s closed _ _ _ x hx
      · exact map_zero _
    | zero => rw [map_zero,map_zero]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul c a _ ha => rw [map_smul,map_smul,ha]

#print axioms construct_tests
end Axes

section Marked
variable {W : Type} [AddCommGroup W] [Module ℝ W] {p m : ℕ}

/-- A transport of the two quotient lattices induced by an isomorphism
of marked polarized objects. The level condition is on the original
integral lattice only. -/
structure Marked (B : LinearMap.BilinForm ℝ W) (base : AddSubgroup W)
    (p m : ℕ) (L M : Set W) (u : W ≃ₗ[ℝ] W) : Prop where
  carries : ∀ x, u x ∈ M ↔ x ∈ L
  isometry : ∀ x y, B (u x) (u y) = B x y
  mark : ∀ x ∈ base, ∃ y ∈ base, (p : ℤ) • (u x - x) = (m : ℤ) • y

variable {B : LinearMap.BilinForm ℝ W} {base ambient : AddSubgroup W}
  {L M : Set W} {u v : W ≃ₗ[ℝ] W}

theorem Marked.clear (a : Marked B base p m L M u)
    (scaled : ∀ x ∈ ambient, (p : ℤ) • x ∈ base) :
    ∀ x ∈ ambient, ∃ y ∈ base, (p : ℤ)^2 • (u x - x) = (m : ℤ) • y := by
  intro x hx
  obtain ⟨y,hy,h⟩ := a.mark _ (scaled x hx)
  exact ⟨y,hy,by rw [sq,mul_smul,smul_sub,← map_zsmul]; exact h⟩

/-- Compare two transports. The additional p is needed for the inverse
on the target lattice. Neither transport has to preserve the base. -/
theorem Marked.unique (a : Marked B base p m L M u) (b : Marked B base p m L M v)
    (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : ∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite)
    (scaled : ∀ x ∈ ambient, (p : ℤ) • x ∈ base)
    (low : (base : Set W) ⊆ L) (low' : (base : Set W) ⊆ M)
    (upper : L ⊆ (ambient : Set W)) (level : 2 < m)
    (cop : IsCoprime (p : ℤ) (m : ℤ)) : u = v := by
  let w := u.trans v.symm
  have comp (x : W) : v (w x) = u x := v.apply_symm_apply (u x)
  have preserve (x y) : B (w x) (w y) = B x y := by
    rw [← b.isometry,comp,comp,a.isometry]
  have carries (x : W) : w x ∈ L ↔ x ∈ L := by
    rw [← b.carries,comp,a.carries]
  have congruence (x : W) (hx : x ∈ ambient) :
      ∃ y ∈ base, (p : ℤ)^3 • (w x - x) = (m : ℤ) • y := by
    obtain ⟨y,hy,ey⟩ := a.clear scaled x hx
    obtain ⟨z,hz,ez⟩ := b.clear scaled x hx
    let t := v.symm (y-z)
    have ht : v t = y-z := v.apply_symm_apply _
    have mem : t ∈ L := (b.carries _).mp (ht.symm ▸ low' (base.sub_mem hy hz))
    refine ⟨_,scaled _ (upper mem),?_⟩
    apply v.injective
    rw [map_zsmul,map_sub,comp,map_zsmul,map_zsmul,ht,pow_succ',mul_smul,
      smul_comm (m : ℤ) (p : ℤ),smul_sub (m : ℤ),← ey,← ez,← smul_sub,sub_sub_sub_cancel_right]
  obtain ⟨s,t,eq⟩ := (cop.pow_left : IsCoprime ((p : ℤ)^3) (m : ℤ))
  have fixe := intermediate_rigidity B positive base ambient spans finite m level
    _ s t eq w.toLinearMap preserve congruence L low upper carries
  exact LinearEquiv.ext fun x => (comp x).symm.trans (congrArg v (fixe x))

#print axioms Marked.unique
end Marked

section Energy
variable {W : Type} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W)
  (block : Fin 16 → X →+ Module.End ℝ W) {coeff p : ℕ}

/-- Compute the squared Hilbert--Schmidt norm on an orthonormal basis.
The bound is independent of the blocks and independent of the prime. -/
inductive Metric (e : R →+ X) (h : R → ℕ) (B : LinearMap.BilinForm ℝ W)
    (block : Fin 16 → X →+ Module.End ℝ W) (coeff : ℕ) : Prop where
  | make (d : ℕ) (v : Fin d → W) (dim : d ≤ coeff) (norm : ∀ j, B (v j) (v j) = 1)
    (hs : ∀ a : Fin 16 → R,
      let M := ∑ k, block k (e (a k))
      ∑ j, B (M (v j)) (M (v j)) = ((∑ k, h (a k) : ℕ) : ℝ)) :
    Metric e h B block coeff

omit [Module ℚ X] in
theorem energy (metric : Metric e h B block coeff)
    (u : W ≃ₗ[ℝ] W) (isom : ∀ x y, B (u x) (u y) = B x y)
    (a : Fin 16 → R) (matrix : (p : ℝ) • u.toLinearMap = ∑ k, block k (e (a k))) :
    (∑ k, h (a k)) ≤ coeff * p^2 := by
  obtain ⟨d,v,dim,norm,hs⟩ := metric
  have eq : ((∑ k, h (a k) : ℕ) : ℝ) = (d : ℝ) * (p : ℝ)^2 := by
    have he := hs a
    dsimp only at he
    rw [← matrix] at he
    rw [← he]
    have each (j) :
        B (((p : ℝ) • u.toLinearMap) (v j)) (((p : ℝ) • u.toLinearMap) (v j)) = (p : ℝ)^2 := by
      change B ((p : ℝ) • u (v j)) ((p : ℝ) • u (v j)) = _
      rw [map_smul,map_smul B,LinearMap.smul_apply,isom,norm,smul_eq_mul,smul_eq_mul,mul_one,sq]
    simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : (∑ k, h (a k)) = d * p^2 := by exact_mod_cast eq
  exact he.trans_le (Nat.mul_le_mul_right _ dim)

#print axioms energy
end Energy
section Orbit
variable {W : Type} [AddCommGroup W] [Module ℝ W]
    (block : Fin 16 → X →+ Module.End ℝ W) (B : LinearMap.BilinForm ℝ W)
    (base ambient : AddSubgroup W) {L M : Set W} {p m coeff : ℕ}

/-- Geometric blocks of one isomorphism and the marked transports
associated with all its conjugates. Only descent of invariant individual
endomorphisms is requested. No bound on the Galois image is used. -/
inductive Orbit (e : R →+ X) (block : Fin 16 → X →+ Module.End ℝ W)
    (B : LinearMap.BilinForm ℝ W) (base : AddSubgroup W)
    (p m : ℕ) (L M : Set W) : Prop where
  | make (S Γ : Type) (_ : Ring S) (_ : Group Γ) (i : R →+* S)
    (α : Γ →* RingAut S) (fix : ∀ x, (∀ g, α g x = x) → ∃ y, i y = x)
    (geom : (Fin 16 → S) → Module.End ℝ W) (faithful : Function.Injective geom)
    (rational : ∀ a : Fin 16 → R, geom (i ∘ a) = ∑ k, block k (e (a k)))
    (z : Fin 16 → S)
    (conjugates : ∀ g, ∃ u : W ≃ₗ[ℝ] W, Marked B base p m L M u ∧
      (p : ℝ) • u.toLinearMap = geom (fun k => α g (z k))) :
    Orbit e block B base p m L M

omit [Module ℚ X] in
theorem Orbit.descend (metric : Metric e h B block coeff)
    (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : ∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite)
    (scaled : ∀ x ∈ ambient, (p : ℤ) • x ∈ base)
    (low : (base : Set W) ⊆ L) (low' : (base : Set W) ⊆ M)
    (upper : L ⊆ (ambient : Set W)) (level : 2 < m)
    (cop : IsCoprime (p : ℤ) (m : ℤ))
    (orbit : Orbit e block B base p m L M) :
    ∃ u : Module.End ℝ W, (∃ a : Fin 16 → R, (∑ k, h (a k)) ≤ coeff * p^2 ∧
      (p : ℝ) • u = ∑ k, block k (e (a k))) ∧
      (∀ x, u x ∈ M ↔ x ∈ L) ∧
      (∀ x y, B (u x) (u y) = B x y) ∧
      ∀ x ∈ ambient, ∃ y ∈ base, (p : ℤ)^2 • (u x - x) = (m : ℤ) • y := by
  obtain ⟨S,Γ,ring,group,i,α,fix,geom,faithful,rational,z,conjugates⟩ := orbit
  obtain ⟨u,hu,eu⟩ := conjugates 1
  rw [map_one] at eu
  change (p : ℝ) • u.toLinearMap = geom z at eu
  have invariant (k) (g) : α g (z k) = z k := by
    obtain ⟨v,hv,ev⟩ := conjugates g
    have he := hv.unique hu positive spans finite scaled low low' upper level cop
    rw [he] at ev
    exact congrFun (faithful (ev.symm.trans eu)) k
  choose a ha using fun k => fix (z k) (invariant k)
  have matrix : (p : ℝ) • u.toLinearMap = ∑ k, block k (e (a k)) :=
    eu.trans ((congrArg geom (show i ∘ a = z from funext ha)).symm.trans (rational a))
  exact ⟨u.toLinearMap,⟨a,energy e h B block metric u hu.isometry a matrix,matrix⟩,
    hu.carries,hu.isometry,hu.clear scaled⟩

#print axioms Orbit.descend
end Orbit

section Graph
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- Subgroups in the moduli construction are required only to be
Galois-stable and equal to their orthogonal for the Weil form. -/
def Eligible (b : LinearMap.BilinForm k V) (D : Set (Module.End k V))
    (U : Submodule k (Quad V)) : Prop :=
  (∀ c ∈ D, ∀ z ∈ U, diag c z ∈ U) ∧
  ∀ z, z ∈ U ↔ ∀ w ∈ U, hyper b z w = 0

def graph (f g : Module.End k V) (t : k) : Submodule k (Quad V) where
  carrier := lagrangian f g t
  zero_mem' := by simp [lagrangian]
  add_mem' {x y} hx hy := by
    change x + y ∈ lagrangian f g t
    change x ∈ lagrangian f g t at hx
    change y ∈ lagrangian f g t at hy
    constructor
    · change x.1.2 + y.1.2 = t • f (x.1.1 + y.1.1)
      rw [hx.1,hy.1,map_add,smul_add]
    · change x.2.1 + y.2.1 = (-t) • g (x.2.2 + y.2.2)
      rw [hx.2,hy.2,map_add,smul_add]
  smul_mem' c x hx := by
    change x ∈ lagrangian f g t at hx
    constructor
    · change c • x.1.2 = t • f (c • x.1.1)
      rw [hx.1,map_smul,smul_comm]
    · change c • x.2.1 = (-t) • g (c • x.2.2)
      rw [hx.2,map_smul,smul_comm]

theorem eligible_graph (b : LinearMap.BilinForm k V) (D : Set (Module.End k V))
    (alt : ∀ x y, b x y = -b y x) (nd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (f g : Module.End k V) (t : k)
    (adj : ∀ x y, b (f x) y = b x (g y))
    (stable : ∀ c ∈ D, ∀ x, c (f x) = f (c x))
    (dual : ∀ c ∈ D, ∀ x, c (g x) = g (c x)) :
    Eligible b D (graph f g t) := by
  have re (x y) : b x (f y) = b (g x) y := by
    rw [alt x (f y), adj, alt y (g x),neg_neg]
  constructor
  · intro c hc z hz
    change z ∈ lagrangian f g t at hz
    constructor
    · change c z.1.2 = t • f (c z.1.1)
      rw [hz.1,map_smul,stable c hc]
    · change c z.2.1 = (-t) • g (c z.2.2)
      rw [hz.2,map_smul,dual c hc]
  · intro z
    constructor
    · exact fun hz w hw => isotropic b f g adj alt t z w hz hw
    · intro orth
      constructor
      · apply sub_eq_zero.mp
        apply nd
        intro y
        have h := orth ((0,0),((-t) • g y,y)) (show _ ∈ lagrangian f g t by
          exact ⟨by simp,rfl⟩)
        simp only [hyper,map_zero,add_zero,map_smul,smul_eq_mul] at h
        rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,adj]
        simp only [neg_mul] at h ⊢
        exact (by simpa only [sub_eq_add_neg,neg_neg,add_comm] using h)
      · apply sub_eq_zero.mp
        apply nd
        intro x
        have h := orth ((x,t • f x),(0,0)) (show _ ∈ lagrangian f g t by
          exact ⟨rfl,by simp⟩)
        simp only [hyper,map_zero,zero_add,map_smul,smul_eq_mul,re] at h
        rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
        simp only [neg_mul] at h ⊢
        exact (by simpa only [sub_eq_add_neg,neg_neg,add_comm] using h)

#print axioms eligible_graph
end Graph

open UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.UniformPoints.PointBounds

/-- Input from geometric realizations for any sufficiently large split prime
over the fixed marked moduli space. There is no short-span input.
The prime bound and squared-norm coefficient are fixed across the family. -/
inductive Realized (e : R →+ X) (h : R → ℕ) (T : R →+ ℤ) (star : R →+ R)
    (coeff U p : ℕ) [Fact p.Prime] : Prop where
  | build (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K) (N σ : ℕ)
    (data : AffineData K N σ)
    (V I W : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
    (_ : AddCommGroup W) (_ : Module ℝ W)
    (E : Submodule (ZMod p) (Module.End (ZMod p) V)) (_ : FiniteDimensional (ZMod p) E)
    (τ : Module.End (ZMod p) V →ₗ[ZMod p] ZMod p)
    (ρ : R →+* Module.End (ZMod p) V) (φ : I → V →ₗ[ZMod p] ZMod p)
    (adj : Module.End (ZMod p) V → Module.End (ZMod p) V)
    (ambient base : AddSubgroup W) (red : W → Quad V) (B : LinearMap.BilinForm ℝ W)
    (m : ℕ)
    (weil : LinearMap.BilinForm (ZMod p) V) (D : Set (Module.End (ZMod p) V))
    (point : Submodule (ZMod p) (Quad V) → Fin N → K)
    (alt : ∀ x y, weil x y = -weil y x)
    (nd : ∀ x, (∀ y, weil x y = 0) → x = 0)
    (pair : ∀ f ∈ E, ∀ x y, weil (f x) y = weil x (adj f y))
    (gal : ∀ f ∈ E, ∀ c ∈ D, ∀ x, c (f x) = f (c x))
    (adjE : ∀ f ∈ E, adj f ∈ E)
    (block : Fin 16 → X →+ Module.End ℝ W)
    (scale : (∀ k (t : ℚ) y, block k (t • y) = (t : ℝ) • block k y))
    (size : ack 23 (σ + 1) ≤ U)
    (kill : ∀ x, ρ x = 0 → ∃ y, x = p • y)
    (sub : ∀ x, ρ x ∈ E)
    (compat : ∀ x, τ (ρ x) = (T x : ZMod p))
    (starTrace : ∀ f ∈ E, ∀ x, τ (adj f * ρ x) = τ (f * ρ (star x)))
    (sep : (∀ y, (∀ i, φ i y = 0) → y = 0))
    (positive : (∀ x : W, x ≠ 0 → 0 < B x x))
    (spans : Submodule.span ℝ (base : Set W) = ⊤)
    (finite : (∀ c : ℝ, {x ∈ ambient | B x x ≤ c}.Finite))
    (hm : 2 < m)
    (ml : m ≤ U)
    (scaled : ∀ x ∈ ambient, (p : ℤ) • x ∈ base)
    (metric : Metric e h B block coeff)
    (surj : (∀ z, ∃ x ∈ ambient, red x = z))
    (zero : (∀ x ∈ base, x ∈ ambient ∧ red x = 0))
    (axes : Axes e ρ φ ambient red block)
    (rational : ∀ H, Eligible weil D H → point H ∈ points (data.field : Set K) data.X)
    (orbits : ∀ H J, Eligible weil D H → Eligible weil D J → point H = point J →
      Orbit e block B base p m {x ∈ ambient | red x ∈ H} {x ∈ ambient | red x ∈ J}) :
    Realized e h T star coeff U p

variable [FiniteDimensional ℚ X] {coeff U p : ℕ}

def schedule (r start coeff U : ℕ) : Budget :=
  ⟨r,start,fun b => coeff * (prime r b U)^2⟩

theorem Realized.quotients [Fact p.Prime] (H : Positive e h T star)
    (s : Short e h b a) (dim : finrank ℚ X ≤ r) (basis : Basis (Fin (finrank ℚ X)) ℤ R)
    (one : h 1 ≤ b) (proper : small e h b ≠ ⊤) (hp : lower r b U < p)
    (closed : ∀ x y, h x ≤ b → h y ≤ b → e (x*y) ∈ small e h b)
    (g : Realized e h T star coeff U p) : Quotients e h b (coeff * p^2) := by
  obtain ⟨K,field,algClosed,charZero,N,σ,data,V,I,W,addV,modV,addW,modW,
    E,fd,τ,ρ,φ,adj,ambient,base,red,B,m,weil,D,point,alt,nd,pair,gal,adjE,block,
    scale,size,kill,sub,compat,starTrace,sep,positive,spans,finite,hm,ml,scaled,metric,surj,zero,
    axes,rational,orbits⟩ := g
  let L := fun f t => {x ∈ ambient | red x ∈ graph f (adj f) t}
  have eligible (f) (hf : f ∈ E) (t) : Eligible weil D (graph f (adj f) t) :=
    eligible_graph weil D alt nd f _ t (pair _ hf) (gal _ hf) (gal _ (adjE _ hf))
  have span : Submodule.span ℝ (ambient : Set W) = ⊤ :=
    by
      apply top_unique
      rw [← spans]
      exact Submodule.span_mono (fun x hx => (zero x hx).1)
  obtain ⟨test,stable,compatible,comm⟩ :=
    construct_tests e h T ρ τ φ ambient red block H s closed compat span axes
  have unit := invertible e h T H s dim hp
  have hi := reduction_span e h T ρ H s unit 1 (Submodule.subset_span ⟨1,one,rfl⟩)
  rw [map_one] at hi
  have nz := (reduction_gram (a := a) e h T ρ τ H compat).trans_ne unit
  have hp' : U + 1 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have cop : IsCoprime (p : ℤ) (m : ℤ) := by
    have prime : p.Prime := Fact.out
    exact (prime.coprime_iff_not_dvd.mpr
      (fun hd => (show m < p by omega).not_ge (Nat.le_of_dvd (by omega) hd))).isCoprime
  obtain ⟨r',q,bezout⟩ := (cop.pow_left : IsCoprime ((p : ℤ)^2) (m : ℤ))
  refine Quotients.build K field algClosed charZero N σ data p inferInstance V J I W addV modV
    inferInstance inferInstance addW modW E fd τ (ρ ∘ a) φ adj ambient base red B m ((p : ℤ)^2) r' q
    (fun i v => test i v) L (fun f t => point (graph f (adj f) t)) block scale (by omega)
    ((residual_rank e h s proper).trans_le (reduction_rank ρ basis kill E sub))
    sep hi nz (fun f hf => reduction_adj e h T ρ τ H s unit f (adj f) (starTrace f hf))
    positive spans finite hm bezout surj zero stable compatible comm
    (fun _ _ _ _ => Iff.rfl) (fun _ hf _ => rational _ (eligible _ hf _)) ?_
  intro f hf s t eq
  have low (w : (ZMod p)ˣ) : (base : Set W) ⊆ L f w := by
    intro x hx
    obtain ⟨mem,hz⟩ := zero x hx
    exact ⟨mem,hz.symm ▸ (graph f (adj f) w).zero_mem⟩
  have upper : L f s ⊆ (ambient : Set W) := fun _ hx => hx.1
  exact Orbit.descend e h block B base ambient metric positive spans finite scaled
    (low s) (low t) upper hm cop (orbits _ _ (eligible _ hf _) (eligible _ hf _) eq)

/-- One presentation bound for the marked moduli space, independent
of the radius, and an elementary energy estimate at all split primes. -/
def AllPrimes (star : R →+ R) (coeff U : ℕ) : Prop :=
  0 < finrank ℚ X →
    ∀ p : ℕ, ∀ [Fact p.Prime], U + 1 < p → p ≡ 1 [MOD 4] →
      Realized e h T star coeff U p

theorem principal (H : Positive e h T star)
    (dim : finrank ℚ X ≤ r) (basis : Basis (Fin (finrank ℚ X)) ℤ R)
    {start : ℕ} (one : h 1 ≤ start) (g : AllPrimes e h T star coeff U) :
    Principal (schedule r start coeff U) T := by
  refine ⟨separates e h T H,X,inferInstance,inferInstance,inferInstance,e,h,H.inj,
    dim,H.submul,H.cs,?_⟩
  intro b hb proper closed
  obtain ⟨J,fint,dec,a,s⟩ := select e h b
  obtain ⟨primeP,large,split⟩ := prime_spec r b U
  let _ : Fact (prime r b U).Prime := ⟨primeP⟩
  exact Realized.quotients e h T H s dim basis (one.trans hb) proper large closed
    (g ((Nat.zero_le _).trans_lt (residual_rank e h s proper)) _ (lt_of_le_of_lt (le_max_left _ _) large) split)

#print axioms Realized.quotients
#print axioms principal

/-- Principal data in geometric terms. Ranks and norm estimates are
fixed once for the family. No function of the radius is an input. -/
def Presented (r start coeff U : ℕ) (T : R →+ ℤ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℚ X) (_ : FiniteDimensional ℚ X)
    (e : R →+ X) (h : R → ℕ) (star : R →+ R),
    Positive e h T star ∧ finrank ℚ X ≤ r ∧ Nonempty (Basis (Fin (finrank ℚ X)) ℤ R) ∧
    h 1 ≤ start ∧ AllPrimes e h T star coeff U

open AV

def Family (g d : ℕ) : Prop :=
  ∃ (r start coeff U : ℕ), ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
    ∀ A : AV K, A.dim ≤ g → ∃ (Z : AV K) (τ : Realization Z) (l : Z.Hom A) (j : A.Hom Z),
      comp l j = ident A ∧ Presented r start coeff U (traceOf τ)

theorem Family.covers {g d : ℕ} (data : Family g d) : ∃ P, Covers g d P := by
  obtain ⟨r,start,coeff,U,datas⟩ := data
  refine ⟨schedule r start coeff U,?_⟩
  intro K _ _ degree A ha
  obtain ⟨Z,τ,l,j,id,X,add,mod,fd,e,h,star,H,dim,⟨basis⟩,one,all⟩ := datas K degree A ha
  exact ⟨Z,τ,l,j,id,principal e h (traceOf τ) H dim basis one all⟩

theorem coleman (input : Count) {g d : ℕ} (data : Family g d) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A : AV K, A.dim ≤ g → represented t A.EndRing :=
  AV.coleman input data.covers

theorem tate (input : Count) (law : QuotientLaw) {g d : ℕ} (data : Family (3*g) d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → TateAt D n A B :=
  AV.uniform_tate input law data.covers

#print axioms Family.covers
#print axioms coleman
#print axioms tate
end Coleman.Local
end
