import frey_mazur.formal.Diagonal
import frey_mazur.formal.Coherence
import frey_mazur.formal.Frame
import frey_mazur.formal.Weil

set_option autoImplicit false
noncomputable section
namespace Coleman.Generated
open AV AV.Power Isotropic Coherence _root_.Coleman.Frame Poincare
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A B : AV K} {m s : ℕ} (D : Poincare.System K)

def forms (l : A.Hom (D.obj A)) : Frame.Forms A := fun _ hp => D.form l hp.pos

def square (A : AV K) : Maps A (Diagonal.Sq A) Bool where
  q i := if i then i₁ A A else i₂ A A
  r i := if i then π₁ A A else π₂ A A
  mult := 1
  pos := one_pos
  split y := by
    rw [Fintype.sum_bool,one_smul]
    exact pair_proj y

def single (q : A.Hom B) (r : B.Hom A) (h : Reverse m q r) (hm : 0 < m) :
    Maps A B Unit where
  q _ := q
  r _ := r
  mult := m
  pos := hm
  split y := by simpa only [Fintype.sum_unique] using h.right y

theorem embed_left (n : ℕ) (x : A.torsion n) :
    AV.restrict n (π₁ A A) (AV.restrict n (i₁ A A) x) = x ∧
    AV.restrict n (π₂ A A) (AV.restrict n (i₁ A A) x) = 0 := by
  rw [← tor_comp,← tor_comp,left_left,right_left,tor_id,tor_zero,pts_zero_hom]
  exact ⟨rfl,rfl⟩

theorem embed_right (n : ℕ) (x : A.torsion n) :
    AV.restrict n (π₁ A A) (AV.restrict n (i₂ A A) x) = 0 ∧
    AV.restrict n (π₂ A A) (AV.restrict n (i₂ A A) x) = x := by
  rw [← tor_comp,← tor_comp,left_right,right_right,tor_id,tor_zero,pts_zero_hom]
  exact ⟨rfl,rfl⟩

variable {D} {l : A.Hom (D.obj A)} {b : B.Hom (D.obj B)}

theorem skew_twice (h : Skew D l) : Skew D (Diagonal.twice D l) := by
  intro n hn x y
  rw [Diagonal.value,Diagonal.value,h n hn,h n hn (AV.restrict n (π₂ A A) x),neg_add]

variable [CharZero K]

theorem positive_twice (h : Positive (forms D l)) :
    Positive (forms D (Diagonal.twice D l)) := by
  refine (square A).scale h (s := 1) one_pos ?_ ?_
  · intro i p hp x y
    cases i <;> simp only [square,forms,one_smul,Diagonal.value,ite_true,ite_false,
      Bool.false_eq_true,(embed_left p x).1,(embed_left p x).2,(embed_right p x).1,
      (embed_right p x).2,map_zero,AddMonoidHom.zero_apply,zero_add,add_zero]
  intro i p hp x y
  cases i <;> simp only [square,forms,one_smul,Diagonal.value,ite_true,ite_false,
    Bool.false_eq_true,(embed_left p x).1,(embed_left p x).2,(embed_right p x).1,
    (embed_right p x).2,map_zero,zero_add,add_zero]

theorem positive_pull {q : A.Hom B} (hq : Cover q) (hs : 0 < s)
    (e : comp (D.op q) (comp b q) = s • l) (h : Positive (forms D l)) :
    Positive (forms D b) := by
  obtain ⟨m,hm,r,t⟩ := reverse_cover hq
  have eq (p : ℕ) (y : B.torsion p) :
      AV.restrict p q (AV.restrict p r y) = m • y := Subtype.ext (t.right y.val)
  refine (single q r t hm).scale h hs ?_ ?_
  · intro _ p hp x y
    have k := D.pull q l b s e hp.pos x (AV.restrict p r y)
    rw [eq,map_nsmul] at k
    exact k
  intro _ p hp x y
  have k := D.pull q l b s e hp.pos (AV.restrict p r y) x
  rw [eq,map_nsmul,AddMonoidHom.smul_apply] at k
  exact k

#print axioms skew_twice
#print axioms positive_twice
#print axioms positive_pull

/-- Only one initial positive map is used for each abelian variety. -/
structure Seed (D : Poincare.System K) where
  initial : ∀ A : AV K, A.Hom (D.obj A)
  cover : ∀ A, Cover (initial A)
  skew : ∀ A, Skew D (initial A)
  trace : ∀ A, Positive (forms D (initial A))

/-- The smallest class containing the given maps and closed under taking
diagonal squares and dividing pullbacks by a positive multiplier. -/
inductive Good (S : Seed D) : {A : AV K} → A.Hom (D.obj A) → Prop
  | base (A : AV K) : Good S (S.initial A)
  | square {A : AV K} (l : A.Hom (D.obj A)) : Good S l → Good S (Diagonal.twice D l)
  | descend {A B : AV K} (q : A.Hom B) (l : A.Hom (D.obj A)) (b : B.Hom (D.obj B))
      (s : ℕ) : Cover q → 0 < s → Good S l → comp (D.op q) (comp b q) = s • l → Good S b

variable (S : Seed D) (c : Compatible D)

include c in
theorem skew (h : Good S l) : Skew D l := by
  induction h with
  | base A => exact S.skew A
  | square _ _ ih => exact skew_twice ih
  | descend _ _ _ _ hq _ _ e ih => exact Coherence.reflect c hq e ih

theorem trace (h : Good S l) : Positive (forms D l) := by
  induction h with
  | base A => exact S.trace A
  | square _ _ ih => exact positive_twice ih
  | descend _ _ _ _ hq hs _ e ih => exact positive_pull hq hs e ih

def cone (S : Seed D) (c : Compatible D) : Cone D where
  good := Good S
  skew _ h := skew S c h
  reflect q hq l b s hs h e := Good.descend q l b s hq hs h e

theorem closed : Diagonal.Closed (cone S c) := fun l e => Good.square l e

theorem principal (a : Poincare.Principal (cone S c) A) : Weil.PositiveTrace a.data :=
  trace S a.pol

#print axioms skew
#print axioms trace
#print axioms closed
#print axioms principal
end Coleman.Generated
end
