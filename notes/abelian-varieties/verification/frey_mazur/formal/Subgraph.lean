import frey_mazur.formal.GraphMap
import frey_mazur.formal.GeoFactor

set_option autoImplicit false
noncomputable section
namespace Coleman.Subgraph
open AV AV.Power AV.Change Model Period GraphMap
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} {n m : ℕ} (Q : Map A B)
local notation "Ω" => AlgebraicClosure K

def image (n : ℕ) : Λ (d A) →+ B.Points := (Cross.point B n).comp Q.lattice

theorem scale (hm : 0 < m) (hn : 0 < n) (z : Λ (d A)) :
    m • image Q (m*n) z = image Q n z := Cross.mul hm hn _

def subgroup : AddSubgroup B.Points where
  carrier := {y | ∃ n : ℕ, 0 < n ∧ ∃ z, image Q n z = y}
  zero_mem' := ⟨1,Nat.one_pos,0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n,hn,z,rfl⟩ ⟨m,hm,w,rfl⟩
    refine ⟨m*n,mul_pos hm hn,m • z + n • w,?_⟩
    rw [map_add,map_nsmul,map_nsmul,scale Q hm hn,Nat.mul_comm m n,scale Q hn hm]
  neg_mem' := by
    rintro _ ⟨n,hn,z,rfl⟩
    exact ⟨n,hn,-z,map_neg _ _⟩

theorem divisible (hm : 0 < m) (y) (hy : y ∈ subgroup Q) :
    ∃ x ∈ subgroup Q, m • x = y := by
  obtain ⟨n,hn,z,rfl⟩ := hy
  exact ⟨_,⟨m*n,mul_pos hm hn,z,rfl⟩,scale Q hm hn z⟩

def Envelope : Prop :=
  ∃ (Z : AV Ω) (i : Z.Hom B.geometric), Z.dim ≤ A.dim ∧ Function.Injective (pts i) ∧
    ∀ y ∈ subgroup Q, ∃ x, pts i x = GeoFactor.send B y

theorem lifts (Z : AV Ω) (i : Z.Hom (product A B).geometric)
    (inj : Function.Injective (pts i))
    (inc : ∀ y ∈ subgroup Q.graph, ∃ x, pts i x = GeoFactor.send (product A B) y)
    (hn : 0 < n) (z : Λ (d A)) :
    ∃ x, n • x = 0 ∧
      pts (comp (geometric_map (π₁ A B)) i) x = GeoFactor.send A (Cross.point A n z) ∧
      pts (comp (geometric_map (π₂ A B)) i) x =
        GeoFactor.send B (Cross.point B n (Q.lattice z)) := by
  obtain ⟨x,hx⟩ := inc (image Q.graph n z) ⟨n,hn,z,rfl⟩
  refine ⟨x,inj ?_,?_⟩
  · rw [map_nsmul,hx,← map_nsmul,show n • image Q.graph n z = 0 from Cross.killed hn _,
      map_zero,map_zero]
  change pts i x = GeoFactor.send _ (Cross.point _ n (Q.graph.lattice z)) at hx
  rw [Q.graph_point hn] at hx
  rw [pts_comp,pts_comp,hx,GeoFactor.eval,GeoFactor.eval,ev_ground,ev_ground,fst_pair,snd_pair]
  exact ⟨rfl,rfl⟩

#print axioms divisible
#print axioms lifts

end Coleman.Subgraph
end
