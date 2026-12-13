import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Padic
namespace PrimeMark
variable {p : ℕ} [hp : Fact p.Prime]

def Short (z : ℤ_[p]) (n : ℕ) (a b : ℤ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ |a| < (p:ℤ)^(2*n) ∧ |b| < (p:ℤ)^(2*n) ∧
    (p : ℤ_[p])^(8*n) ∣ (a:ℤ_[p]) + z * b

lemma vanishes {n : ℕ} {a : ℤ} (h : (p : ℤ_[p])^n ∣ (a:ℤ_[p]))
    (ha : |a| < (p:ℤ)^n) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((PadicInt.pow_p_dvd_int_iff n a).mp h)
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs]
  exact ha.trans_le (le_abs_self _)

lemma second_nonzero {z : ℤ_[p]} {n : ℕ} {a b : ℤ} (h : Short z n a b) :
    b ≠ 0 := by
  obtain ⟨hn,ha,_,hd⟩ := h
  rintro rfl
  simp only [Int.cast_zero,mul_zero,add_zero] at hd
  exact hn.resolve_right (not_not.mpr rfl)
    (vanishes ((pow_dvd_pow _ (show 2*n ≤ 8*n by omega)).trans hd) ha)

lemma slope {z : ℤ_[p]} {n : ℕ} {a b c d : ℤ} (hn : 1 ≤ n)
    (h : Short z n a b) (g : Short z (n+1) c d) : a*d = c*b := by
  obtain ⟨_,ha,hb,hd⟩ := h
  obtain ⟨_,hc,hd',he⟩ := g
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0:ℤ) < p := by omega
  apply sub_eq_zero.mp
  apply vanishes (p:=p) (n:=8*n)
  · push_cast
    rw [show (a:ℤ_[p])*d - c*b = (a+z*b)*d - (c+z*d)*b by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : 8*n ≤ 8*(n+1))).trans he) _)
  · have l : |a| * |d| < (p:ℤ)^(2*n) * p^(2*(n+1)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha.le hd' (abs_nonneg _) (by positivity)
    have r : |b| * |c| < (p:ℤ)^(2*n) * p^(2*(n+1)) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hb.le hc (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_mul, mul_comm |c|]
    apply (add_lt_add l r).trans_le
    rw [← two_mul, ← pow_add]
    apply (mul_le_mul_of_nonneg_right hp2 (by positivity)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by omega) (by omega)

/-- No rational approximation hypothesis in the conclusion. The equality
    holds in the actual ring of p-adic integers, for every prime. -/
theorem rational_of_short (z : ℤ_[p]) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n ≥ N, ∃ a b, Short z n a b) :
    ∃ a b : ℤ, b ≠ 0 ∧ (a:ℤ_[p]) + z * b = 0 := by
  classical
  choose! a b H using h
  have aux : ∀ n ≥ N, a N * b n = a n * b N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := slope (hN.trans hn) (H n hn) (H (n+1) (by omega))
      apply mul_left_cancel₀ (second_nonzero (H n hn))
      calc
        b n * (a N * b (n+1)) = (a N * b n) * b (n+1) := by ring
        _ = (a n * b (n+1)) * b N := by rw [ih]; ring
        _ = b n * (a (n+1) * b N) := by rw [e]; ring
  refine ⟨a N,b N, second_nonzero (H N le_rfl),?_⟩
  let x : ℤ_[p] := a N + z*b N
  change x = 0
  by_contra hx
  let n := N + x.valuation
  have hn : N ≤ n := by dsimp [n]; omega
  have hb : (b n:ℤ_[p]) ≠ 0 := by exact_mod_cast second_nonzero (H n hn)
  have hd : (p:ℤ_[p])^(8*n) ∣ x * b n := by
    have e := congrArg (fun t : ℤ => (t:ℤ_[p])) (aux n hn)
    simp only [Int.cast_mul] at e
    rw [show x * b n = ((a n:ℤ_[p])+z*b n) * b N by dsimp [x]; rw [add_mul,e]; ring]
    exact dvd_mul_of_dvd_left (H n hn).2.2.2 _
  have hbig := (PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hx hb) (8*n)).mp
    (by rw [Ideal.mem_span_singleton]; exact hd)
  rw [PadicInt.valuation_mul hx hb] at hbig
  have hh : 2*n ≤ (b n:ℤ_[p]).valuation := by dsimp [n] at *; omega
  have hu := (PadicInt.mem_span_pow_iff_le_valuation _ hb (2*n)).mpr hh
  rw [Ideal.mem_span_singleton] at hu
  exact (second_nonzero (H n hn)) (vanishes hu (H n hn).2.2.1)

#print axioms vanishes
#print axioms second_nonzero
#print axioms slope
#print axioms rational_of_short
end PrimeMark
