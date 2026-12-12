import frey_mazur.formal.Poincare

set_option autoImplicit false
noncomputable section
namespace Coleman.Frame
open AV AV.Change AV.Power Model Poincare
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {m n : ℕ} {I : Type} [Fintype I]

/-- A finite family of maps splitting multiplication by m on B. -/
structure Maps (A B : AV K) (I : Type) [Fintype I] where
  q : I → A.Hom B
  r : I → B.Hom A
  mult : ℕ
  pos : 0 < mult
  split : ∀ y, ∑ i, pts (q i) (pts (r i) y) = mult • y

variable (F : Maps A B I)

def Maps.inc (i : I) := geometric_map (F.q i)
def Maps.pr (i : I) := geometric_map (F.r i)
def Maps.entry (i j : I) := sandwich (F.pr i) (F.inc j)
def Maps.matrix (i : I) := comp (F.inc i) (F.pr i)

def atPoint {U V : Type} [AddCommGroup U] [AddCommGroup V] (x : U) : (U →+ V) →+ V where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

def atEnd (x : B.Points) : AddMonoid.End B.Points →+ B.Points := atPoint x

theorem Maps.decomp : (∑ i, F.matrix i) = F.mult • (1 : B.geometric.EndRing) := by
  apply geo_inj B
  rw [map_sum,map_nsmul,map_one]
  apply AddMonoidHom.ext
  intro x
  have eq (i) : geoRep B (F.matrix i) x = pts (F.q i) (pts (F.r i) x) := by
    rw [← ev_end,Maps.matrix,ev_comp,Maps.inc,Maps.pr,ev_ground,ev_ground]
  change atEnd x (∑ i, geoRep B (F.matrix i)) = atEnd x (F.mult • 1)
  rw [map_sum,map_nsmul]
  exact (Finset.sum_congr rfl (fun i _ => eq i)).trans (F.split x)

theorem Maps.product (i k : I) (u v : B.geometric.EndRing) :
    ∑ j, F.entry i j u * F.entry j k v = F.mult • F.entry i k (u*v) := by
  have t (j : I) : F.entry i j u * F.entry j k v = F.entry i k (u * F.matrix j * v) := by
    change comp (comp (F.pr i) (comp u (F.inc j))) (comp (F.pr j) (comp v (F.inc k))) =
      comp (F.pr i) (comp (comp (comp u (comp (F.inc j) (F.pr j))) v) (F.inc k))
    simp only [reassociate]
  simp only [t]
  rw [← map_sum,← Finset.sum_mul,← Finset.mul_sum,F.decomp,mul_smul_comm,mul_one,
    smul_mul_assoc,map_nsmul]

theorem Maps.recover (u : B.geometric.EndRing) (h : ∀ i j, F.entry i j u = 0) :
    (F.mult * F.mult) • u = 0 := by
  have z (i j : I) : F.matrix i * u * F.matrix j = 0 := by
    have e : F.matrix i * u * F.matrix j = comp (F.inc i) (comp (F.entry i j u) (F.pr j)) := by
      change comp (comp (comp (F.inc i) (F.pr i)) u) (comp (F.inc j) (F.pr j)) =
        comp (F.inc i) (comp (comp (F.pr i) (comp u (F.inc j))) (F.pr j))
      simp only [reassociate]
    rw [e,h,zero_comp,comp_zero]
  have t : (∑ i, F.matrix i) * u * (∑ i, F.matrix i) = 0 := by
    rw [Finset.sum_mul,Finset.sum_mul]
    simp only [Finset.mul_sum,z,Finset.sum_const_zero]
  rw [F.decomp,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul] at t
  exact t

theorem Maps.detect [CharZero K] {u : B.geometric.EndRing} (hu : u ≠ 0) :
    ∃ i j, F.entry i j u ≠ 0 := by
  by_contra! h
  have eq := congrArg (geoRep B) (F.recover u h)
  rw [map_nsmul,map_zero] at eq
  apply hu
  apply geo_inj B
  rw [map_zero]
  apply AddMonoidHom.ext
  apply Isotropic.cancel (Nat.mul_pos F.pos F.pos)
  intro x
  change _ • atEnd x (geoRep B u) = (F.mult * F.mult) • atEnd x 0
  rw [← map_nsmul,eq,map_zero,smul_zero]

#print axioms Maps.decomp
#print axioms Maps.product
#print axioms Maps.detect

abbrev Forms (A : AV K) :=
  ∀ p : ℕ, p.Prime → A.torsion p →+ A.torsion p →+ ZMod p

def Paired (a : Forms A) (u v : A.geometric.EndRing) : Prop :=
  ∃ N : ℕ, ∀ p, ∀ hp : Nat.Prime p, N < p → ∀ x y,
    a p hp (Dual.atTor p u x) y = a p hp x (Dual.atTor p v y)

def Positive (a : Forms A) : Prop :=
  ∃ T : A.geometric.EndRing →+ ℤ, ∀ u v, Paired a u v → u ≠ 0 → 0 < T (u*v)

variable {a : Forms A} {b : Forms B}

def Maps.trace (T : A.geometric.EndRing →+ ℤ) : B.geometric.EndRing →+ ℤ :=
  ∑ i, T.comp (F.entry i i)

theorem Maps.trace_eval (T : A.geometric.EndRing →+ ℤ) (u v : B.geometric.EndRing) :
    F.mult • F.trace T (u*v) = ∑ i, ∑ j, T (F.entry i j u * F.entry j i v) := by
  unfold Maps.trace
  have e : (∑ i, T.comp (F.entry i i)) (u*v) = ∑ i, T.comp (F.entry i i) (u*v) :=
    map_sum (atPoint (u*v)) (fun i => T.comp (F.entry i i)) _
  rw [e,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← map_sum,F.product,map_nsmul,AddMonoidHom.comp_apply]

theorem Maps.transfer [CharZero K] (p : Positive a)
    (h : ∀ (i j : I) (u v : B.geometric.EndRing), Paired b u v →
      Paired a (F.entry i j u) (F.entry j i v)) : Positive b := by
  obtain ⟨T,ht⟩ := p
  refine ⟨F.trace T,fun u v e ne => ?_⟩
  have nn (i j : I) : 0 ≤ T (F.entry i j u * F.entry j i v) := by
    by_cases hn : F.entry i j u = 0
    · rw [hn,zero_mul,map_zero]
    exact (ht _ _ (h i j u v e) hn).le
  obtain ⟨i,j,nz⟩ := F.detect ne
  have t : 0 < F.mult • F.trace T (u*v) := by
    rw [F.trace_eval]
    exact Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => nn x y)
      ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun y _ => nn i y)
        ⟨j,Finset.mem_univ _,ht _ _ (h i j u v e) nz⟩⟩
  rw [nsmul_eq_mul] at t
  exact pos_of_mul_pos_right t (Int.natCast_nonneg _)

#print axioms Maps.trace_eval
#print axioms Maps.transfer

theorem Maps.act {p : ℕ} (i j : I) (u : B.geometric.EndRing) (x : A.torsion p) :
    Dual.atTor p (F.entry i j u) x =
      AV.restrict p (F.r i) (Dual.atTor p u (AV.restrict p (F.q j) x)) := by
  change Dual.atTor p (comp (F.pr i) (comp u (F.inc j))) x = _
  rw [Dual.compose,Dual.compose,Maps.pr,Maps.inc,Dual.ground,Dual.ground]

/-- Matrix entries of an adjoint pair are transposed adjoint pairs. -/
theorem Maps.scale [CharZero K] (pos : Positive a) {s : ℕ} (hs : 0 < s)
    (l : ∀ (i : I) (p : ℕ) hp x y,
      F.mult • b p hp (AV.restrict p (F.q i) x) y = s • a p hp x (AV.restrict p (F.r i) y))
    (r : ∀ (i : I) (p : ℕ) hp x y,
      F.mult • b p hp y (AV.restrict p (F.q i) x) = s • a p hp (AV.restrict p (F.r i) y) x) :
    Positive b := by
  apply F.transfer pos
  intro i j u v h
  obtain ⟨N,h⟩ := h
  refine ⟨max N s,fun p hp lt x y => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (s : ZMod p) ≠ 0 := fun eq =>
    (show s < p by omega).not_ge (Nat.le_of_dvd hs ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  have eq : s • a p hp (Dual.atTor p (F.entry i j u) x) y =
      s • a p hp x (Dual.atTor p (F.entry j i v) y) := by
    rw [F.act,F.act,← r,← l,h p hp (by omega)]
  rw [nsmul_eq_mul,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ nz eq

#print axioms Maps.scale
end Coleman.Frame
end
