import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FermatDirect
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Three subspaces suffice for a stable kernel. -/
theorem three (M : Submodule K V) (R S : V →ₗ[K] V)
    (two : (2:K) ≠ 0)
    (r : ∀ x, R (R (R x)) = x) (s : ∀ x, S (S x) = x)
    (sr : ∀ x, R (S x) = S (R (R x)))
    (rot : ∀ x ∈ M, R x ∈ M) (ref : ∀ x ∈ M, S x ∈ M)
    (plus : ∀ x ∈ M, R x=x → S x=x → x=0)
    (minus : ∀ x ∈ M, R x=x → S x= -x → x=0)
    (other : ∀ x ∈ M, x + R x + R (R x)=0 → S x=x → x=0)
    (x : V) (hx : x ∈ M) : x=0 := by
  have inv (y : V) (hy : y ∈ M) (ey : R y = y) : y=0 := by
    have a := plus (y+S y) (M.add_mem hy (ref y hy))
      (by rw [map_add,sr,ey,ey]) (by rw [map_add,s,add_comm])
    have b := minus (y-S y) (M.sub_mem hy (ref y hy))
      (by rw [map_sub,sr,ey,ey]) (by rw [map_sub,s,neg_sub])
    have eq : (2:K) • y=0 := by
      rw [two_smul]
      simpa only [add_add_sub_cancel,zero_add] using congrArg₂ (·+·) a b
    exact (smul_eq_zero.mp eq).resolve_left two
  have cyc (y : V) (hy : y ∈ M) : y+R y+R (R y)=0 := by
    apply inv _ (M.add_mem (M.add_mem hy (rot y hy)) (rot _ (rot y hy)))
    rw [map_add,map_add,r,add_comm _ y,add_assoc]
  have neg (y : V) (hy : y ∈ M) : S y = -y := by
    exact eq_neg_of_add_eq_zero_left
      (other (S y+y) (M.add_mem (ref _ hy) hy) (cyc _ (M.add_mem (ref _ hy) hy))
        (by rw [map_add,s,add_comm]))
  have e := sr x
  rw [neg _ hx,map_neg,neg _ (rot _ (rot _ hx)),neg_inj] at e
  apply inv _ hx
  calc
    R x = R (R x) := e
    _ = R (R (R x)) := congrArg R e
    _ = x := r x

theorem phase (a b c w : K) (line : a+b+c=0) (root : w^2-w+1=0) :
    b+(1-w)*a = -w*(a+(1-w)*c) := by
  linear_combination line - c*root

theorem trace_basis (a b d : K) :
    a+b*d+(a-b*d)=2*a ∧ a+b*d-(a-b*d)=d*(2*b) := by
  constructor <;> ring

theorem budget (p g A B C h L i : ℕ) (hp : p=2*g+1)
    (big : A>g) (cost : A+B+C+2*h+6 ≤ p)
    (l : L=max B (2*h)) (degree : i ≤ L+3) :
    L ≤ g-6 ∧ A-1+(2+i) ≤ p-2 := by omega

theorem exact_size (p k : ℕ) (hp : p ≤ 10000) (hk : k ≤ 10000) :
    k*p*p+p < 2^53 ∧ (32*p*p+p)*p < 2^53 := by
  have a := Nat.mul_le_mul hp hp
  have b := Nat.mul_le_mul hk a
  have c := Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left 32 a) hp) hp
  rw [mul_assoc,mul_assoc 32]
  omega

#print axioms three
#print axioms phase
#print axioms trace_basis
#print axioms budget
#print axioms exact_size
end FermatDirect
