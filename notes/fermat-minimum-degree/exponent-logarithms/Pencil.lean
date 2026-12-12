import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatPencil
open Polynomial

/-- Number of parameters after excluding prime-field nodes having
at least three entries. R is the sum of min(s,3) at prime-field nodes,
U counts nodes outside the prime field, V counts cusp clusters. -/
theorem budget (P R U V N poles : ℕ)
    (saved : 2 ≤ R+U+V-N)
    (order : poles + R+U+V ≤ P) :
    poles < P-1-N := by omega

theorem last_pair (P a h b : ℕ) (size : 10 ≤ P)
    (cost : a+2*h=2+2*b) (c : a≤3) (s : h ≤ b) :
    a = 2 ∧ h = b ∧ 3 < P := by omega

theorem exception (p n : ℕ) (size : 11 ≤ p)
    (res : (p%6=1 ∧ n+7=p) ∨ (p%6=5 ∧ n+5=p))
    (twice : 2*n ≤ p-1) : p=13 ∧ n=6 ∧ 2*n=p-1 := by omega

theorem large (p g A B C h L i : ℕ) (hp : p=2*g+1)
    (big : g<A) (cost : A+B+C+2*h=p-1) (pair : 3 ≤ h)
    (l : L+A=p-1) (row : i+1<L) :
    6 ≤ L ∧ L ≤ g-1 ∧ 2*h ≤ L ∧ B+6 ≤ L ∧ C+6 ≤ L ∧
      A-1+(2+i) ≤ p-2 := by omega

/-- When the top coefficient agrees, the correction uses the
differing index and j other indices bounded by P-1. -/
theorem corrected (P a j m : ℕ) (pos : j>0) (size : 2 ≤ P)
    (bound : a+(P+1)*j ≤ m+(P-1)*j) : a+j<m := by
  have t := Nat.mul_sub_right_distrib P 1 j
  have h := Nat.mul_le_mul_right j (show 1 ≤ P by omega)
  rw [Nat.add_mul,one_mul] at bound
  rw [one_mul] at h t
  omega

theorem deep (p P j a b l : ℕ) (hp : p=P+1) (h : 1 ≤ j) (pos : 1 ≤ a)
    (den : P*b ≤ j-1) :
    l+P+P*(j+b) < l+2*(a+p*j-1) := by
  have h1 := Nat.mul_le_mul_left P h
  have e : p*j=P*j+j := by rw [hp,add_mul,one_mul]
  rw [Nat.mul_add, e]
  omega

theorem trace_degrees (P r a j : ℕ) (gap : r+2 ≤ P)
    (above : 2 ≤ a) (loss : j+2*(a-1) ≤ r) :
    j+a < r+1 ∧ r+1 ≤ P-1 := by omega

variable {K : Type*} [Field K]

theorem root_test (V : K[X]) (m : K) (unit : m ≠ 0)
    (a : V.eval m = 0) (b : (X * derivative V).eval m = 0)
    (c : (X * derivative (X * derivative V)).eval m = 0) :
    V.eval m = 0 ∧ (derivative V).eval m = 0 ∧
      (derivative (derivative V)).eval m = 0 := by
  simp only [eval_mul, eval_X] at b
  have y := (mul_eq_zero.mp b).resolve_left unit
  simp only [derivative_mul,derivative_X,one_mul,eval_mul,eval_X,eval_add,
    y,zero_add] at c
  exact ⟨a,y,(mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left unit)).resolve_left unit⟩

theorem leading (G : K[X]) (s : Finset K) (d : ℕ) (size : d ≤ s.card)
    (degree : G.natDegree ≤ d) (skip : (0:K) ∉ s) (zero : G.eval 0=0)
    (van : ∀ x ∈ s, G.eval x=0) : G.coeff d = 0 := by
  classical
  have h : G=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert 0 s)
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx|hx
      · rwa [hx]
      · exact van _ hx
    · rw [Finset.card_insert_of_notMem skip]
      omega
  simp [h]

#print axioms budget
#print axioms last_pair
#print axioms exception
#print axioms large
#print axioms corrected
#print axioms deep
#print axioms trace_degrees
#print axioms root_test
#print axioms leading
end FermatPencil
