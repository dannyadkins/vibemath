import frey_mazur.formal.GeoFactor
import frey_mazur.formal.Character

set_option autoImplicit false
noncomputable section
namespace Coleman.Transpose
open AV AV.Power Isotropic Values
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] {A B : AV K} {n d : ℕ}
    {a : Radical.Form A} {b : Radical.Form B} (P : a.Quotient) (Q : b.Quotient)

/-- A relation with a denominator on the original two systems of forms. -/
def Scaled (a : Radical.Form A) (b : Radical.Form B)
    (f : A.Points →+ B.Points) (r : B.Points →+ A.Points) (d : ℕ) : Prop :=
  ∀ n, 0 < n → ∀ x y, n • x = 0 → n • y = 0 → a.e n x (r y) = d • b.e n (f x) y

variable {f : A.Points →+ B.Points} {r : B.Points →+ A.Points}

omit [CharZero K] in
theorem kill {x : A.Points} (f : A.Points →+ B.Points) (hx : n • x = 0) : n • f x = 0 := by
  rw [← map_nsmul,hx,map_zero]

theorem vanish (hd : 0 < d) (h : Scaled a b f r d) (y : B.Points) (hy : d • pts Q.q y = 0) :
    pts P.q (r y) = 0 := by
  have e : d • y ∈ b.H := (Q.ker _).mp (by rw [map_nsmul,hy])
  have k : (b.k*d) • y = 0 := by rw [mul_smul]; exact e.1
  have hn := Nat.mul_pos b.pos hd
  rw [P.ker,a.criterion hn (kill r k)]
  intro x hx
  rw [h _ hn x y hx k,← b.scale hn (kill f hx) k]
  exact (b.criterion hn (by rw [smul_comm _ d,k,smul_zero])).mp e _ (kill f hx)

def ret (n : ℕ) (f : A.Points →+ B.Points) (x : A.torsion n) : B.torsion n :=
  ⟨f x.val,kill f x.property⟩

theorem pairing (hd : 0 < d) (h : Scaled a b f r d) {g : Q.obj.Points →+ P.obj.Points}
    (desc : ∀ y, g (d • pts Q.q y) = pts P.q (r y))
    (hn : 0 < n) (x : A.torsion n) (z : Q.obj.torsion n) :
    Character.pair Q hn (ret n f x) z = Character.pair P hn x (ret n g z) := by
  obtain ⟨u,hu⟩ := divide Q.obj hd z.val
  obtain ⟨y,hy⟩ := Q.cover.1.isIsogeny.1 u
  have zy : pts Q.q (d • y) = z.val := by rw [map_nsmul,hy,hu]
  have t : pts P.q (r y) = (ret n g z).val := by rw [← desc,hy,hu];rfl
  have k : (b.k*n) • (d • y) = 0 := Character.kill_second Q zy
  let m := d*b.k
  have hm := Nat.mul_pos hd b.pos
  have ky : (m*n) • y = 0 := by rw [← mul_smul,mul_comm _ d,← mul_assoc] at k;exact k
  obtain ⟨v,hv⟩ := divide A hm x.val
  have kv : (m*n) • v = 0 := by rw [mul_comm,mul_smul,hv]; exact x.property
  have e : m • f v = (ret n f x).val := by rw [← map_nsmul,hv];rfl
  have pn := Nat.mul_pos hm hn
  apply Values.inj hn
  rw [Character.eval,Character.eval,
    Character.evaluate_at Q hn hm e zy (by rw [smul_comm _ d,ky,smul_zero]),
    Character.evaluate_at P hn hm hv t (kill r ky),h _ pn v y kv ky,b.scale pn (kill f kv) ky]

#print axioms vanish
#print axioms pairing

theorem ground (q : A.Hom B) (u : B.Hom A)
    (hd : 0 < d) (h : Scaled a b (pts q) (pts u) d) :
    ∃ v : Q.obj.Hom P.obj, ∀ n hn x z, Character.pair Q (n := n) hn (AV.restrict n q x) z =
      Character.pair P hn x (AV.restrict n v z) := by
  obtain ⟨v,hv⟩ := GeoFactor.factor Q.cover hd (comp P.q u) (by
    intro y hy
    rw [pts_comp]
    exact vanish P Q hd h y hy)
  refine ⟨v,fun n hn x z => pairing P Q hd h (g := pts v) ?_ hn x z⟩
  intro y
  rw [hv,pts_comp]

theorem geometric (q : A.geometric.Hom B.geometric) (u : B.geometric.Hom A.geometric)
    (hd : 0 < d) (h : Scaled a b (ev q) (ev u) d) :
    ∃ v : Q.obj.geometric.Hom P.obj.geometric, ∀ n hn x z,
      Character.pair Q (n := n) hn (Dual.atTor n q x) z =
      Character.pair P hn x (Dual.atTor n v z) := by
  obtain ⟨v,hv⟩ := GeoFactor.geometric Q.cover hd (comp (geometric_map P.q) u) (by
    intro y hy
    rw [ev_comp,ev_ground]
    exact vanish P Q hd h y hy)
  refine ⟨v,fun n hn x z => pairing P Q hd h (g := ev v) ?_ hn x z⟩
  intro y
  rw [hv,ev_comp,ev_ground]

#print axioms ground
#print axioms geometric
end Coleman.Transpose
end
