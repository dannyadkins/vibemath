import frey_mazur.formal.Harmony

set_option autoImplicit false
noncomputable section
namespace Coleman.Expression
open AV AV.Power AV.Change Model Period Poincare IntegralForm Harmony
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {a n m : ℕ}
    {K : Type} [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (S : Hodge.System K)

theorem single (C : Rect a a) (i j : Fin a) :
    form C (Pi.single i 1) (Pi.single j 1) = C i j := by
  simp [form]

theorem div (C : Rect a a) (hm : 0 < m) (h : ∀ x y, frac m (form C x y) = 0) :
    ∃ M : Rect a a, ∀ n x y, frac (m*n) (form C x y) = frac n (form M x y) := by
  have d (i j : Fin a) : (m : ℤ) ∣ C i j := by
    have e := h (Pi.single i 1) (Pi.single j 1)
    rw [single,frac_eq hm,map_eq_zero_iff _ (Values.inj hm)] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  choose f hf using d
  let M : Rect a a := Matrix.of f
  have eq : C = m • M := Matrix.ext fun i j => (hf i j).trans (nsmul_eq_mul m _).symm
  refine ⟨M,fun n x y => ?_⟩
  rw [eq,form,Matrix.smul_mulVec,dotProduct_smul,frac_mul hm,form]

def pt (A : AV K) (hn : 0 < n) (x : Λ (d A)) : A.torsion n :=
  ⟨Cross.point A n x,Cross.killed hn x⟩

theorem onto (hn : 0 < n) : Function.Surjective (pt A hn) := by
  intro x
  obtain ⟨u,h⟩ := Cross.onto hn x.property
  exact ⟨u,Subtype.ext h⟩

def G (q : A.Hom B) := Cross.act (geometric_map q)

theorem image (q : A.Hom B) (hn : 0 < n) (x : Λ (d A)) :
    AV.restrict n q (pt A hn x) = pt B hn (G q x) :=
  Subtype.ext ((ev_ground q _).symm.trans (Cross.eval _ hn x))

abbrev dual := (data S).system

def b (l : A.Hom ((dual S).obj A)) (hn : 0 < n) (x y : Λ (d A)) :=
  Values.embed hn ((dual S).form l hn (pt A hn x) (pt A hn y))

def Represents (l : A.Hom ((dual S).obj A)) (M : Rect (d A) (d A)) : Prop :=
  ∀ n hn x y, b S l (n := n) hn x y = frac n (form M x y)

theorem numerator (l : A.Hom ((dual S).obj A)) :
    ∃ (m : ℕ) (C : Rect (d A) (d A)), 0 < m ∧ ∀ n hn x y,
      b S l (n := n) hn x y = frac (m*n) (form C x y) := by
  obtain ⟨m,hm,w,hw⟩ := Coherence.reverse_cover ((data S).quotient A).cover
  let f := comp w l
  let F := LinearMap.toMatrix' (G f).toIntLinearMap
  let M := (S.H A).M
  refine ⟨m,M * F,hm,?_⟩
  intro n hn x y
  have h := Nat.mul_pos hm hn
  let Y := Cross.point A (m*n) y
  have hy : pts ((data S).quotient A).q (pts f Y) = (AV.restrict n l (pt A hn y)).val := by
    refine (congrArg (pts ((data S).quotient A).q) (pts_comp w l Y)).trans ?_
    exact (hw.right (pts l Y)).trans
      (((map_nsmul (pts l) m Y).symm).trans (congrArg (pts l) (Cross.mul hm hn y)))
  have ky : (m*n) • pts f Y = 0 := by rw [← map_nsmul,show (m*n) • Y = 0 from
    Cross.killed h y,map_zero]
  have e := Character.evaluate_at ((data S).quotient A) hn hm (x := pt A hn x)
    (z := AV.restrict n l (pt A hn y)) (Cross.mul hm hn x) hy ky
  unfold b
  rw [(dual S).value]
  refine (Character.eval ((data S).quotient A) hn (pt A hn x) (AV.restrict n l (pt A hn y))).trans
    (e.trans ?_)
  change PeriodForm.evaluate A M (m*n) (Cross.point A (m*n) x)
    (pts f (Cross.point A (m*n) y)) = _
  have k : F *ᵥ y = G f y := LinearMap.toMatrix'_mulVec _ _
  rw [← ev_ground,Cross.eval _ h,PeriodForm.value M h,form,form,← Matrix.mulVec_mulVec,k]
  rfl

theorem exists_matrix (l : A.Hom ((dual S).obj A)) : ∃ M, Represents S l M := by
  obtain ⟨m,C,hm,h⟩ := numerator S l
  have zero (x y) : frac m (form C x y) = 0 := by
    have e := h 1 one_pos x y
    rw [mul_one,b,Subsingleton.elim ((dual S).form _ _ _ _) 0,map_zero] at e
    exact e.symm
  obtain ⟨M,e⟩ := div C hm zero
  exact ⟨M,fun n hn x y => (h n hn x y).trans (e n x y)⟩

#print axioms div
#print axioms image
#print axioms numerator
#print axioms exists_matrix

theorem unique {l : A.Hom ((dual S).obj A)} {M N : Rect (d A) (d A)}
    (h : Represents S l M) (k : Represents S l N) : M = N := by
  apply Matrix.ext
  intro i j
  apply sep 0
  intro p hp _
  rw [← single M i j,← single N i j,← h p hp.pos,← k p hp.pos]

theorem alt {l : A.Hom ((dual S).obj A)} {M : Rect (d A) (d A)}
    (h : Represents S l M) (sk : Coherence.Skew (dual S) l) : Mᵀ = -M := by
  apply Matrix.ext
  intro i j
  change M j i = -M i j
  apply sep 0
  intro p hp _
  rw [← single M j i,← single M i j,frac_neg hp.pos,← h p hp.pos,← h p hp.pos,
    b,b,sk p hp.pos,map_neg]

theorem unit {M : Rect (d A) (d A)} (l : Poincare.Principal (cone S) A)
    (h : Represents S l.l M) : M.det.natAbs = 1 := by
  by_contra ne
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd ne
  let _ : Fact p.Prime := ⟨hp⟩
  let T := (Int.castRingHom (ZMod p)).mapMatrix M
  have inj : Function.Injective T.mulVec := by
    intro x y eq
    obtain ⟨u,rfl⟩ := Reduction.onto p x
    obtain ⟨v,rfl⟩ := Reduction.onto p y
    apply (Cross.eq_iff (A := A) hp.pos _ _).mp
    suffices pt A hp.pos u = pt A hp.pos v from congrArg Subtype.val this
    rw [← l.inv_l (pt A hp.pos u),← l.inv_l (pt A hp.pos v)]
    apply congrArg
    apply sub_eq_zero.mp
    apply (dual S).nd A p hp.pos
    intro z
    obtain ⟨w,rfl⟩ := onto hp.pos z
    rw [map_sub,sub_eq_zero]
    apply Values.inj hp.pos
    change b S l.l hp.pos w u = b S l.l hp.pos w v
    rw [h p hp.pos,h p hp.pos,frac_eq hp.pos,frac_eq hp.pos,
      IntegralForm.cast,IntegralForm.cast]
    change Values.embed hp.pos (Reduction.reduce p w ⬝ᵥ T *ᵥ Reduction.reduce p u) =
      Values.embed hp.pos (Reduction.reduce p w ⬝ᵥ T *ᵥ Reduction.reduce p v)
    rw [show T *ᵥ Reduction.reduce p u =
        T *ᵥ Reduction.reduce p v from eq]
  have nz := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj))
  apply nz
  unfold T
  rw [← RingHom.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact hdiv))

#print axioms unique
#print axioms alt
#print axioms unit
end Coleman.Expression
end
