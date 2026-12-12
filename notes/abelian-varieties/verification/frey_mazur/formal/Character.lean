import frey_mazur.formal.Radical

set_option autoImplicit false
noncomputable section
namespace Coleman.Character
open AV AV.Power Isotropic Values Radical
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] {A : AV K} {n m : ℕ}
    {a : Radical.Form A} (Q : a.Quotient)

def pre (a : Radical.Form A) (x : A.torsion n) := (divide A a.pos x.val).choose
def lift (z : Q.obj.torsion n) := (Q.cover.1.isIsogeny.1 z.val).choose

theorem pre_spec (a : Radical.Form A) (x : A.torsion n) : a.k • pre a x = x.val :=
  (divide A a.pos x.val).choose_spec

omit [CharZero K] in
theorem lift_spec (z : Q.obj.torsion n) : pts Q.q (lift Q z) = z.val :=
  (Q.cover.1.isIsogeny.1 z.val).choose_spec

omit [CharZero K] in
theorem kill_first {x : A.torsion n} {t : A.Points} (ht : a.k • t = x.val) :
    (a.k*n) • t = 0 := by
  rw [mul_comm,mul_smul,ht]
  exact x.property

omit [CharZero K] in
theorem in_kernel {z : Q.obj.torsion n} {y : A.Points} (hy : pts Q.q y = z.val) :
    n • y ∈ a.H :=
  (Q.ker _).mp (by rw [map_nsmul,hy]; exact z.property)

omit [CharZero K] in
theorem kill_second {z : Q.obj.torsion n} {y : A.Points} (hy : pts Q.q y = z.val) :
    (a.k*n) • y = 0 := by
  rw [mul_smul]
  exact (in_kernel Q hy).1

def value (x : A.torsion n) (z : Q.obj.torsion n) : W :=
  a.e (a.k*n) (pre a x) (lift Q z)

theorem compute (hn : 0 < n) {x : A.torsion n} {z : Q.obj.torsion n}
    {t y : A.Points} (ht : a.k • t = x.val) (hy : pts Q.q y = z.val) :
    value Q x z = a.e (a.k*n) t y := by
  have pn := Nat.mul_pos a.pos hn
  have ht' := kill_first (pre_spec a x)
  have hy' := kill_second Q (lift_spec Q z)
  have ky := kill_second Q hy
  have kt := kill_first ht
  unfold value
  trans a.e (a.k*n) (pre a x) y
  · apply sub_eq_zero.mp
    rw [← a.sub pn ht' hy' ky]
    apply (a.criterion pn (by rw [smul_sub,hy',ky,sub_self])).mp _ _ ht'
    rw [← Q.ker,map_sub,lift_spec,hy,sub_self]
  apply sub_eq_zero.mp
  rw [← a.sub_left pn ht' kt ky]
  have k : a.k • (pre a x - t) = 0 := by rw [smul_sub,pre_spec,ht,sub_self]
  have h := in_kernel Q hy
  rw [a.skew _ pn _ _ (by rw [smul_sub,ht',kt,sub_self]) ky, mul_comm a.k n,
    a.change _ _ a.pos hn _ _ (by rw [mul_comm]; exact ky) k,
    a.skew _ a.pos _ _ h.1 k,h.2 _ k,neg_zero,neg_zero]

theorem second (hn : 0 < n) (x : A.torsion n) (y z : Q.obj.torsion n) :
    value Q x (y+z) = value Q x y + value Q x z := by
  have eq : pts Q.q (lift Q y + lift Q z) = (y+z).val := by
    rw [map_add,lift_spec,lift_spec]; rfl
  rw [compute Q hn (pre_spec a x) eq]
  exact a.add _ (Nat.mul_pos a.pos hn) _ _ _ (kill_first (pre_spec a x))
    (kill_second Q (lift_spec Q y)) (kill_second Q (lift_spec Q z))

theorem first (hn : 0 < n) (x y : A.torsion n) (z : Q.obj.torsion n) :
    value Q (x+y) z = value Q x z + value Q y z := by
  have eq : a.k • (pre a x + pre a y) = (x+y).val := by
    rw [smul_add,pre_spec,pre_spec]; rfl
  rw [compute Q hn eq (lift_spec Q z)]
  exact a.add_left (Nat.mul_pos a.pos hn) (kill_first (pre_spec a x))
    (kill_first (pre_spec a y)) (kill_second Q (lift_spec Q z))

#print axioms compute
#print axioms second
#print axioms first

/-- The division formula also holds at a larger common multiple used for
two varieties with different radical exponents. -/
theorem evaluate_at (hn : 0 < n) (hm : 0 < m) {x : A.torsion n} {z : Q.obj.torsion n}
    {t y : A.Points} (ht : m • t = x.val) (hy : pts Q.q y = z.val) (ky : (m*n) • y = 0) :
    value Q x z = a.e (m*n) t y := by
  obtain ⟨u,hu⟩ := divide A a.pos t
  have k : a.k • (m • u) = x.val := by rw [smul_comm,hu,ht]
  have e : (a.k*(m*n)) • u = 0 := by
    rw [mul_comm,mul_smul,hu,mul_comm,mul_smul,ht]
    exact x.property
  have f := a.change _ _ (Nat.mul_pos hm hn) a.pos u y e ky
  rw [hu,mul_left_comm] at f
  rw [compute Q hn k hy,← f]
  exact (a.change _ _ (Nat.mul_pos a.pos hn) hm u y
    (by rw [mul_left_comm]; exact e) (kill_second Q hy)).symm

def form (hn : 0 < n) : A.torsion n →+ Q.obj.torsion n →+ W :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (value Q x) (second Q hn x))
    (fun x y => AddMonoidHom.ext (first Q hn x y))

theorem killed (hn : 0 < n) (x : A.torsion n) (z : Q.obj.torsion n) :
    n • form Q hn x z = 0 := by
  have hz : n • z = 0 := Subtype.ext z.property
  rw [← map_nsmul,hz,map_zero]

def pair (hn : 0 < n) : A.torsion n →+ Q.obj.torsion n →+ ZMod n :=
  Values.bilinear hn (form Q hn) (killed Q hn)

theorem eval (hn : 0 < n) (x : A.torsion n) (z : Q.obj.torsion n) :
    Values.embed hn (pair Q hn x z) = value Q x z :=
  Values.eval hn _ _ x z

theorem recover (hn : 0 < n) (x y : A.torsion n) :
    Values.embed hn (pair Q hn x (AV.restrict n Q.q y)) = a.e n x.val y.val := by
  rw [eval]
  have h := compute Q hn (x := x) (z := AV.restrict n Q.q y) (pre_spec a x)
    (y := y.val) rfl
  rw [h,a.change _ _ hn a.pos _ _ (kill_first (pre_spec a x)) y.property,pre_spec]

theorem nd (hn : 0 < n) (z : Q.obj.torsion n)
    (h : ∀ x, pair Q hn x z = 0) : z = 0 := by
  apply Subtype.ext
  change z.val = 0
  rw [← lift_spec Q z,Q.ker,a.criterion (Nat.mul_pos a.pos hn) (kill_second Q (lift_spec Q z))]
  intro t ht
  have k : n • (a.k • t) = 0 := by rw [← mul_smul,mul_comm,ht]
  let x : A.torsion n := ⟨_,k⟩
  rw [← compute Q hn (x := x) (t := t) rfl (lift_spec Q z),← eval Q hn,h,map_zero]

#print axioms evaluate_at
#print axioms recover
#print axioms nd

theorem compatible (hn : 0 < n) (hm : 0 < m)
    (x : A.torsion (m*n)) (z : Q.obj.torsion (m*n)) (y : A.torsion n) (w : Q.obj.torsion n)
    (hx : m • x.val = y.val) (hz : m • z.val = w.val) :
    Coherence.reduce n m (pair Q (Nat.mul_pos hm hn) x z) = pair Q hn y w := by
  have hy : a.k • (m • pre a x) = y.val := by rw [smul_comm,pre_spec,hx]
  have hw : pts Q.q (m • lift Q z) = w.val := by rw [map_nsmul,lift_spec,hz]
  apply Values.inj hn
  rw [Values.reduce hn hm,eval,eval,compute Q hn hy hw]
  unfold value
  rw [← a.scale (Nat.mul_pos a.pos (Nat.mul_pos hm hn))
    (kill_first (pre_spec a x)) (kill_second Q (lift_spec Q z)),mul_left_comm]
  exact a.change _ _ (Nat.mul_pos a.pos hn) hm _ _ (by
    rw [mul_left_comm];exact kill_first (pre_spec a x)) (kill_second Q hw)

theorem galois (hn : 0 < n) (σ : Gal K) :
    ∃ c : ZMod n → ZMod n, ∀ x z, pair Q hn (act σ x) (act σ z) = c (pair Q hn x z) := by
  obtain ⟨c,hc⟩ := a.gal _ (Nat.mul_pos a.pos hn) σ
  refine ⟨fun t => Function.invFun (Values.embed hn) (c (Values.embed hn t)),fun x z => ?_⟩
  have hx : a.k • action A σ (pre a x) = (act σ x).val := by
    rw [← map_nsmul,pre_spec]; rfl
  have hz : pts Q.q (action A σ (lift Q z)) = (act σ z).val := by
    rw [← action_pts,lift_spec]; rfl
  have e : Values.embed hn (pair Q hn (act σ x) (act σ z)) =
      c (Values.embed hn (pair Q hn x z)) := by
    rw [eval,eval,compute Q hn hx hz,hc _ _ (kill_first (pre_spec a x)) (kill_second Q (lift_spec Q z))]
    rfl
  dsimp only
  rw [← e,Function.leftInverse_invFun (Values.inj hn) _]

#print axioms compatible
#print axioms galois
end Coleman.Character
end
