import frey_mazur.formal.Poincare

set_option autoImplicit false
noncomputable section
namespace Coleman.Diagonal
open AV AV.Power Model Isotropic Poincare
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {n : ℕ} (D : Poincare.System K)

abbrev Sq (A : AV K) := product A A

def twice (l : A.Hom (D.obj A)) : (Sq A).Hom (D.obj (Sq A)) :=
  comp (D.op (π₁ A A)) (comp l (π₁ A A)) + comp (D.op (π₂ A A)) (comp l (π₂ A A))

def twiceInv (w : (D.obj A).Hom A) : (D.obj (Sq A)).Hom (Sq A) :=
  comp (i₁ A A) (comp w (D.op (i₁ A A))) + comp (i₂ A A) (comp w (D.op (i₂ A A)))

theorem add (f g : A.Hom B) (x : A.Points) :
    pts (f+g) x = pts f x + pts g x := map_add (AV.evaluate x) f g

theorem tor_add (f g : A.Hom B) (x : A.torsion n) :
    AV.restrict n (f+g) x = AV.restrict n f x + AV.restrict n g x :=
  Subtype.ext (add f g x.val)

theorem value (l : A.Hom (D.obj A)) (hn : 0 < n) (x y : (Sq A).torsion n) :
    D.form (twice D l) hn x y =
    D.form l hn (AV.restrict n (π₁ A A) x) (AV.restrict n (π₁ A A) y) +
    D.form l hn (AV.restrict n (π₂ A A) x) (AV.restrict n (π₂ A A) y) := by
  simp only [D.value,twice,tor_add,tor_comp,map_add,D.natural]

theorem forward (l : A.Hom (D.obj A)) (x : (Sq A).Points) :
    pts (twice D l) x = pts (D.op (π₁ A A)) (pts l (pts (π₁ A A) x)) +
      pts (D.op (π₂ A A)) (pts l (pts (π₂ A A) x)) := by
  simp only [twice,add,pts_comp]

theorem back (w : (D.obj A).Hom A) (z : (D.obj (Sq A)).Points) :
    pts (twiceInv D w) z = pair (pts w (pts (D.op (i₁ A A)) z))
      (pts w (pts (D.op (i₂ A A)) z)) := by
  simp only [twiceInv,add,pts_comp,pair]

variable [CharZero K] (E : ∀ X, Betti (D.obj X))

include E in
theorem op_proj (z : (D.obj (Sq A)).Points) :
    pts (D.op (π₁ A A)) (pts (D.op (i₁ A A)) z) +
    pts (D.op (π₂ A A)) (pts (D.op (i₂ A A)) z) = z := by
  have e : comp (D.op (π₁ A A)) (D.op (i₁ A A)) +
      comp (D.op (π₂ A A)) (D.op (i₂ A A)) = ident (D.obj (Sq A)) := by
    apply ground_ext (E _)
    intro p hp y
    apply sub_eq_zero.mp
    apply D.nd _ p hp.pos
    intro x
    have eq : AV.restrict p (i₁ A A) (AV.restrict p (π₁ A A) x) +
        AV.restrict p (i₂ A A) (AV.restrict p (π₂ A A) x) = x := Subtype.ext (pair_proj x.val)
    rw [map_sub,tor_id,tor_add,tor_comp,tor_comp,map_add,← D.natural,← D.natural,
      ← D.natural,← D.natural,← AddMonoidHom.add_apply,← map_add,eq,sub_self]
  rw [← pts_comp,← pts_comp,← add,e,pts_ident]

include E in
theorem parts (l : A.Hom (D.obj A)) (x : (Sq A).Points) :
    pts (D.op (i₁ A A)) (pts (twice D l) x) = pts l (pts (π₁ A A) x) ∧
    pts (D.op (i₂ A A)) (pts (twice D l) x) = pts l (pts (π₂ A A) x) := by
  have self (i : A.Hom (Sq A)) (p : (Sq A).Hom A)
      (h : comp p i = ident A) (y) : pts (D.op i) (pts (D.op p) y) = y := by
    simpa only [one_smul] using D.dual_comp (E A) i p (n := 1)
      (fun z => by rw [← pts_comp,h,pts_ident,one_smul]) y
  have other (i : A.Hom (Sq A)) (p : (Sq A).Hom A)
      (h : comp p i = 0) (y) : pts (D.op i) (pts (D.op p) y) = 0 := by
    simpa only [zero_smul] using D.dual_comp (E A) i p (n := 0)
      (fun z => by rw [← pts_comp,h,pts_zero_hom,zero_smul]) y
  rw [forward,map_add,map_add,self _ _ (left_left A A),self _ _ (right_right A A),
    other _ _ (right_left A A),other _ _ (left_right A A),add_zero,zero_add]
  exact ⟨rfl,rfl⟩

include E in
theorem reverse {l : A.Hom (D.obj A)} {w : (D.obj A).Hom A} (r : Reverse n l w) :
    Reverse n (twice D l) (twiceInv D w) := by
  constructor
  · intro x
    rw [back,(parts D E l x).1,(parts D E l x).2,r.left,r.left]
    conv => rhs; rw [← pair_proj x]
    simp only [pair,map_nsmul,smul_add]
  · intro z
    rw [forward,back,fst_pair,snd_pair,r.right,r.right,map_nsmul,map_nsmul,
      ← smul_add,op_proj D E]

include E in
theorem killed (l : A.Hom (D.obj A)) (x y : A.Points) :
    pts (twice D l) (pair x y) = 0 ↔ pts l x = 0 ∧ pts l y = 0 := by
  constructor
  · intro h
    have p := parts D E l (pair x y)
    rw [h,map_zero,map_zero,fst_pair,snd_pair] at p
    exact ⟨p.1.symm,p.2.symm⟩
  rintro ⟨hx,hy⟩
  rw [forward,fst_pair,snd_pair,hx,hy,map_zero,map_zero,zero_add]

#print axioms value
#print axioms op_proj
#print axioms reverse
#print axioms killed

variable {D} {C : Cone D}

/-- Closure of the positive cone under squares. -/
def Closed (C : Cone D) : Prop :=
  ∀ {A : AV K} (l : A.Hom (D.obj A)), C.good l → C.good (twice D l)

variable (P : Closed C) (a : Poincare.Principal C A)

def square (E : ∀ X, Betti (D.obj X)) (P : Closed C) (a : Poincare.Principal C A) :
    Poincare.Principal C (Sq A) :=
  ⟨twice D a.l,twiceInv D a.w,P _ a.pol,reverse D E a.inv⟩

def four (E : ∀ X, Betti (D.obj X)) (P : Closed C) (a : Poincare.Principal C A) :
    Poincare.Principal C (X A) := square E P (square E P a)

theorem square_eval (x y : (Sq A).torsion n) (hp : n.Prime) :
    (square E P a).data.e n hp x y =
      a.data.e n hp (AV.restrict n (π₁ A A) x) (AV.restrict n (π₁ A A) y) +
      a.data.e n hp (AV.restrict n (π₂ A A) x) (AV.restrict n (π₂ A A) y) :=
  value D a.l hp.pos x y

theorem product : Dual.IsProduct a.data (four E P a).data := by
  intro p hp x y
  unfold four
  rw [square_eval,square_eval,square_eval,Fin.sum_univ_four,← add_assoc]
  simp only [← tor_comp]
  rfl

#print axioms square
#print axioms product
end Coleman.Diagonal
end
