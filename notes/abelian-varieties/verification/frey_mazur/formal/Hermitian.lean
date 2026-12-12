import frey_mazur.formal.Expression

set_option autoImplicit false
noncomputable section
namespace Coleman.Hermitian
open AV AV.Power AV.Change Model Period Poincare IntegralForm Harmony Expression Riemann
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj Matrix
variable {a n m : ℕ}
    {K : Type} [Field K] [NumberField K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (S : Hodge.System K)

def tensor (M : Rect a a) : LinearMap.BilinForm ℝ (RealSpace a) where
  toFun x := {
    toFun := real M x
    map_add' := by intro y z; rw [real,Matrix.mulVec_add,dotProduct_add]; rfl
    map_smul' := by intro c y; rw [real,Matrix.mulVec_smul,dotProduct_smul]; rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    exact add_dotProduct x y _
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    exact smul_dotProduct c x _

theorem ext {V : Type} [AddCommGroup V] [Module ℝ V]
    {F G : RealSpace a →ₗ[ℝ] V} (h : ∀ z, F (vec z) = G (vec z)) : F = G := by
  apply LinearMap.ext
  intro x
  rw [Riemann.expand x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,map_smul,h]

theorem test {P Q : LinearMap.BilinForm ℝ (RealSpace a)}
    (e : ∀ x y, P (vec x) (vec y) = Q (vec x) (vec y)) (x y : RealSpace a) :
    P x y = Q x y := by
  rw [show P = Q from ext fun u => ext (e u)]

def F (q : A.Hom B) := Cross.action (geometric_map q)

theorem F_vec (q : A.Hom B) (x) : F q (vec x) = vec (G q x) :=
  (Cross.act_eq _ _).symm

theorem F_J (q : A.Hom B) (x) : F q ((S.H A).J x) = (S.H B).J (F q x) :=
  S.linear _ x

theorem detect {x y : Λ (d A)} (h : ∀ n : ℕ, 0 < n → Cross.point A n x = Cross.point A n y) :
    x = y := by
  funext i
  apply sep 0
  intro p hp _
  have e : (x i : ZMod p) = (y i : ZMod p) :=
    congrFun ((Cross.eq_iff hp.pos _ _).mp (h p hp.pos)) i
  rw [frac_eq hp.pos,frac_eq hp.pos,e]

theorem G_pt (q : A.Hom B) (hn : 0 < n) (x : Λ (d A)) :
    Cross.point B n (G q x) = pts q (Cross.point A n x) :=
  (congrArg Subtype.val (image q hn x)).symm

theorem both (A : AV K) (x : RealSpace (d (Diagonal.Sq A))) :
    F (i₁ A A) (F (π₁ A A) x) + F (i₂ A A) (F (π₂ A A) x) = x := by
  have e : (F (i₁ A A)).comp (F (π₁ A A)) + (F (i₂ A A)).comp (F (π₂ A A)) =
      LinearMap.id := by
    apply Torus.eq_on_vec
    intro z
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.id_apply,
      F_vec,F_vec,F_vec,F_vec,← map_add]
    apply congrArg vec
    apply detect (A := Diagonal.Sq A)
    intro n hn
    rw [map_add,G_pt _ hn,G_pt _ hn,G_pt _ hn,G_pt _ hn]
    exact pair_proj _
  exact DFunLike.congr_fun e x

theorem surjective (q : A.Hom B) (hq : Cover q) : Function.Surjective (F q) := by
  obtain ⟨m,hm,r,hr⟩ := Coherence.reverse_cover hq
  have e : (F q).comp (F r) = m • LinearMap.id := by
    apply Torus.eq_on_vec
    intro z
    rw [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,F_vec,F_vec,← map_nsmul]
    apply congrArg vec
    apply detect (A := B)
    intro n hn
    rw [G_pt _ hn,G_pt _ hn,map_nsmul,hr.right]
  intro x
  refine ⟨(m : ℝ)⁻¹ • F r x,?_⟩
  rw [map_smul,← LinearMap.comp_apply,e,LinearMap.smul_apply,LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)]

#print axioms both
#print axioms surjective

variable {l : A.Hom ((dual S).obj A)} {r : B.Hom ((dual S).obj B)}
    {M : Rect (d A) (d A)} {N : Rect (d B) (d B)}

theorem pull (q : A.Hom B) (h : Represents S l M) (k : Represents S r N)
    (e : comp ((dual S).op q) (comp r q) = m • l) (x y : RealSpace (d A)) :
    real N (F q x) (F q y) = m • real M x y := by
  have t (u v : Λ (d A)) : form N (G q u) (G q v) = m • form M u v := by
    apply sep 0
    intro p hp _
    have z : frac p (m • form M u v) = m • frac p (form M u v) := by
      rw [frac_eq hp.pos,frac_eq hp.pos,← map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
        Int.cast_mul,Int.cast_natCast]
    rw [z,← k p hp.pos,← h p hp.pos,b,b,← Expression.image,← Expression.image,
      (dual S).pull q l r m e,map_nsmul]
  refine test (P := (tensor N).comp (F q) (F q)) (Q := m • tensor M) ?_ x y
  intro u v
  change real N (F q (vec u)) (F q (vec v)) = m • real M (vec u) (vec v)
  rw [F_vec,F_vec,real_vec,real_vec,t,nsmul_eq_mul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]

theorem square {C : Rect (d (Diagonal.Sq A)) (d (Diagonal.Sq A))}
    (h : Represents S l M) (k : Represents S (Diagonal.twice (dual S) l) C)
    (x y : RealSpace (d (Diagonal.Sq A))) :
    real C x y =
      real M (F (π₁ A A) x) (F (π₁ A A) y) + real M (F (π₂ A A) x) (F (π₂ A A) y) := by
  have t (u v : Λ (d (Diagonal.Sq A))) : form C u v =
      form M (G (π₁ A A) u) (G (π₁ A A) v) + form M (G (π₂ A A) u) (G (π₂ A A) v) := by
    apply sep 0
    intro p hp _
    rw [frac_add hp.pos,← k p hp.pos,← h p hp.pos,← h p hp.pos,b,b,b,Diagonal.value,
      Expression.image,Expression.image,Expression.image,Expression.image,map_add]
  refine test (P := tensor C) (Q := (tensor M).comp (F (π₁ A A)) (F (π₁ A A)) +
    (tensor M).comp (F (π₂ A A)) (F (π₂ A A))) ?_ x y
  intro u v
  change real C (vec u) (vec v) = real M (F (π₁ A A) (vec u)) (F (π₁ A A) (vec v)) +
    real M (F (π₂ A A) (vec u)) (F (π₂ A A) (vec v))
  simp only [F_vec,real_vec,t,Int.cast_add]

#print axioms pull
#print axioms square

structure Nice (S : Hodge.System K) (A : AV K) (M : Rect (d A) (d A)) : Prop where
  symm : ∀ x y, real M x ((S.H A).J y) = real M y ((S.H A).J x)
  pos : ∀ x, x ≠ 0 → 0 < real M x ((S.H A).J x)

theorem Nice.nonneg (h : Nice S A M) (x) : 0 ≤ real M x ((S.H A).J x) := by
  by_cases hx : x = 0
  · rw [hx,real,zero_dotProduct]
  exact (h.pos x hx).le

theorem nice_square {C : Rect (d (Diagonal.Sq A)) (d (Diagonal.Sq A))}
    (h : Represents S l M) (k : Represents S (Diagonal.twice (dual S) l) C)
    (ok : Nice S A M) : Nice S (Diagonal.Sq A) C := by
  constructor
  · intro x y
    rw [square S h k,square S h k,F_J S,F_J S,F_J S,F_J S,
      ok.symm (F (π₁ A A) x),ok.symm (F (π₂ A A) x)]
  intro x hx
  rw [square S h k,F_J S,F_J S]
  by_cases z : F (π₁ A A) x = 0
  · have ne : F (π₂ A A) x ≠ 0 := by
      intro e
      exact hx ((both A x).symm.trans (by rw [z,e,map_zero,map_zero,add_zero]))
    exact add_pos_of_nonneg_of_pos (ok.nonneg S _) (ok.pos _ ne)
  exact add_pos_of_pos_of_nonneg (ok.pos _ z) (ok.nonneg S _)

theorem nice_pull (q : A.Hom B) (hq : Cover q) (hm : 0 < m)
    (h : Represents S l M) (k : Represents S r N)
    (e : comp ((dual S).op q) (comp r q) = m • l) (ok : Nice S A M) : Nice S B N := by
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := surjective q hq x
    obtain ⟨v,rfl⟩ := surjective q hq y
    rw [← F_J S,← F_J S,pull S q h k e,pull S q h k e,ok.symm]
  intro x hx
  obtain ⟨u,rfl⟩ := surjective q hq x
  have hu : u ≠ 0 := fun z => hx ((congrArg (F q) z).trans (map_zero _))
  rw [← F_J S,pull S q h k e,nsmul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr hm) (ok.pos _ hu)

#print axioms nice_square
#print axioms nice_pull

theorem initial (A : AV K) : Represents S ((data S).initial A) (S.H A).M := by
  intro n hn x y
  exact ((data S).recover A hn (pt A hn x) (pt A hn y)).trans
    (PeriodForm.value (S.H A).M hn x y)

theorem generated (h : Generated.Good ((data S).seed (positive S)) l) :
    ∃ M, Represents S l M ∧ Nice S A M := by
  induction h with
  | base A => exact ⟨(S.H A).M,initial S A,(S.H A).symm,(S.H A).pos⟩
  | square l _ ih =>
    obtain ⟨M,h,ok⟩ := ih
    obtain ⟨C,k⟩ := exists_matrix S (Diagonal.twice (dual S) l)
    exact ⟨C,k,nice_square S h k ok⟩
  | descend q l r m hq hm _ e ih =>
    obtain ⟨M,h,ok⟩ := ih
    obtain ⟨N,k⟩ := exists_matrix S r
    exact ⟨N,k,nice_pull S q hq hm h k e ok⟩

theorem principal (u : Poincare.Principal (cone S) A) :
    ∃ M : Rect (d A) (d A), Represents S u.l M ∧ Nice S A M ∧ Mᵀ = -M ∧ M.det.natAbs = 1 := by
  obtain ⟨M,h,ok⟩ := generated S u.pol
  exact ⟨M,h,ok,Expression.alt S h ((cone S).skew _ u.pol),Expression.unit S u h⟩

#print axioms initial
#print axioms generated
#print axioms principal
end Coleman.Hermitian
end
