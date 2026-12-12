import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Range

namespace FermatHigher

abbrev Costs := ℕ × ℕ × ℕ × ℕ
abbrev Block := ℕ × Costs

def dot (f : Costs) (a b c d : ℕ) :=
  a*f.1 + b*f.2.1 + c*f.2.2.1 + d*f.2.2.2

/-- Multiplicities of nonpivot columns, in units of six degrees.
The last four coordinates are the negated columns after row reduction. -/
inductive Total : List Block → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Total [] 0 0 0 0 0
  | cons {l : List Block} {cost x y z w : ℕ} (b : Block) (n : ℕ)
      (t : Total l cost x y z w) :
    Total (b::l) (n*b.1+cost) (n*b.2.1+x) (n*b.2.2.1+y)
      (n*b.2.2.2.1+z) (n*b.2.2.2.2+w)

def Bound (p N : ℕ) (f : Costs) (l : List Block) : Prop :=
  ∀ e x y z w, Total l e x y z w → ∀ a b c d : ℕ,
    a ≡ x [MOD p] → b ≡ y [MOD p] → c ≡ z [MOD p] → d ≡ w [MOD p] →
    0 < e + dot f a b c d → N ≤ e + dot f a b c d

def test (p N : ℕ) (f : Costs) : List Block → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], cap, X, Y, Z, W =>
    let cost := dot f (X%p) (Y%p) (Z%p) (W%p)
    decide (cap < cost ∨ (cap + 1 = N ∧ cost = 0))
  | b::l, cap, X, Y, Z, W =>
    decide (0 < b.1) &&
      (List.range (cap/b.1+1)).all fun n =>
        test p N f l (cap-n*b.1) (n*b.2.1+X) (n*b.2.2.1+Y)
          (n*b.2.2.2.1+Z) (n*b.2.2.2.2+W)

theorem test_ok {p N : ℕ} {f : Costs}
    {l : List Block} {cap X Y Z W e x y z w : ℕ}
    (t : Total l e x y z w) (limit : cap < N)
    (h : test p N f l cap X Y Z W = true)
    (left : ℕ) (hx : dot f ((x+X)%p) ((y+Y)%p) ((z+Z)%p) ((w+W)%p) = left)
    (small : left + e ≤ cap) : cap + 1 = N ∧ left + e = 0 := by
  induction t generalizing cap X Y Z W with
  | nil =>
    simp only [test, decide_eq_true_eq] at h
    simp only [Nat.zero_add] at hx
    rw [hx] at h
    omega
  | cons b n t ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    have hn : n < cap / b.1 + 1 := Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le h.1).mpr (by omega))
    have step := ih (by omega : cap - n*b.1 < N) (h.2 n hn)
      (by simpa only [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using hx) (by omega)
    omega

theorem certificate {p N : ℕ} {f : Costs} {l : List Block}
    (ok : 0 < N ∧ N ≤ p ∧ 0 < f.1 ∧ 0 < f.2.1 ∧
      0 < f.2.2.1 ∧ 0 < f.2.2.2 ∧ test p N f l (N-1) 0 0 0 0 = true) :
    Bound p N f l := by
  obtain ⟨_,_,fa,fb,fc,fd,h⟩ := ok
  intro e x y z w t a b c d ha hb hc hd pos
  apply Nat.le_of_not_gt
  intro bad
  have small : a < p ∧ b < p ∧ c < p ∧ d < p := by
    have := Nat.le_mul_of_pos_right a fa
    have := Nat.le_mul_of_pos_right b fb
    have := Nat.le_mul_of_pos_right c fc
    have := Nat.le_mul_of_pos_right d fd
    unfold dot at bad
    omega
  obtain ⟨sa,sb,sc,sd⟩ := small
  have eq : dot f ((x+0)%p) ((y+0)%p) ((z+0)%p) ((w+0)%p) = dot f a b c d := by
    unfold Nat.ModEq at ha hb hc hd
    simp only [Nat.add_zero, ← ha, ← hb, ← hc, ← hd, Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sb, Nat.mod_eq_of_lt sc, Nat.mod_eq_of_lt sd]
  have res := test_ok t (by omega) h _ eq (by omega)
  omega

#print axioms certificate

set_option maxHeartbeats 40000000
set_option maxRecDepth 16384

theorem bound_149 : Bound 149 24 (2, 2, 3, 1) [(5, 89, 129, 75, 0), (4, 57, 36, 80, 0), (4, 124, 50, 72, 0), (4, 29, 84, 72, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_149

theorem bound_193 : Bound 193 31 (1, 1, 1, 1) [(24, 175, 78, 63, 0), (3, 20, 116, 131, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_193

theorem bound_311 : Bound 311 51 (1, 1, 1, 1) [(38, 63, 296, 223, 228), (6, 245, 117, 135, 307), (3, 4, 210, 265, 88)] := by
  apply certificate
  decide +kernel

#print axioms bound_311

theorem bound_331 : Bound 331 54 (1, 1, 1, 1) [(24, 108, 119, 60, 0), (14, 296, 264, 228, 0), (12, 326, 261, 112, 0), (1, 264, 19, 263, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_331

theorem bound_349 : Bound 349 57 (1, 1, 3, 1) [(33, 13, 231, 6, 0), (8, 31, 163, 280, 0), (7, 5, 290, 23, 0), (4, 301, 15, 41, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_349

theorem bound_397 : Bound 397 65 (1, 2, 5, 1) [(37, 130, 67, 293, 0), (12, 162, 166, 123, 0), (8, 106, 165, 379, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_397

theorem bound_401 : Bound 401 66 (1, 1, 2, 1) [(37, 96, 139, 177, 0), (19, 378, 37, 279, 0), (3, 15, 33, 199, 0), (3, 314, 193, 148, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_401

theorem bound_409 : Bound 409 67 (1, 1, 1, 1) [(50, 275, 55, 168, 0), (8, 311, 374, 355, 0), (6, 233, 390, 296, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_409

theorem bound_419 : Bound 419 69 (1, 4, 7, 1) [(36, 382, 236, 83, 0), (10, 160, 379, 311, 0), (10, 298, 224, 26, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_419

theorem bound_421 : Bound 421 69 (1, 1, 1, 1) [(35, 49, 62, 212, 0), (24, 228, 10, 73, 0), (4, 419, 30, 317, 0), (2, 148, 320, 241, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_421

theorem bound_433 : Bound 433 71 (2, 2, 2, 1) [(51, 296, 362, 112, 0), (7, 18, 161, 40, 0), (4, 140, 267, 136, 0), (3, 413, 77, 146, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_433

theorem bound_457 : Bound 457 75 (1, 1, 1, 1) [(51, 119, 177, 176, 0), (19, 352, 78, 405, 0), (1, 444, 204, 334, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_457

theorem bound_461 : Bound 461 76 (1, 3, 4, 1) [(62, 28, 306, 139, 0), (6, 434, 156, 323, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_461

theorem bound_463 : Bound 463 76 (1, 2, 7, 1) [(47, 334, 303, 315, 0), (19, 130, 161, 149, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_463

theorem bound_467 : Bound 467 77 (1, 16, 20, 1) [(40, 1, 1, 1, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_467

theorem bound_487 : Bound 487 80 (1, 1, 8, 1) [(46, 250, 407, 6, 0), (24, 238, 81, 482, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_487

theorem bound_491 : Bound 491 81 (11, 1, 1, 1) [(70, 1, 0, 0, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_491

theorem bound_509 : Bound 509 84 (1, 1, 1, 1) [(61, 499, 74, 18, 0), (9, 200, 71, 23, 0), (7, 66, 125, 227, 0), (3, 109, 112, 279, 0), (1, 145, 128, 472, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_509

theorem bound_523 : Bound 523 86 (1, 2, 3, 1) [(63, 64, 382, 248, 0), (8, 154, 505, 180, 0), (5, 53, 80, 371, 0), (4, 253, 80, 248, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_523

theorem bound_541 : Bound 541 89 (1, 4, 7, 1) [(40, 401, 146, 207, 0), (19, 203, 88, 330, 0), (18, 479, 308, 5, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_541

theorem bound_547 : Bound 547 90 (1, 4, 38, 1) [(46, 2, 1, 1, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_547

theorem bound_557 : Bound 557 92 (1, 2, 3, 1) [(44, 57, 203, 383, 0), (42, 501, 355, 175, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_557

theorem bound_577 : Bound 577 95 (3, 38, 1, 1) [(54, 1, 1, 0, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_577

theorem bound_587 : Bound 587 97 (15, 19, 23, 1) [(40, 1, 1, 1, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_587

theorem bound_593 : Bound 593 98 (1, 3, 3, 1) [(57, 443, 275, 438, 0), (34, 151, 319, 156, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_593

theorem bound_601 : Bound 601 99 (1, 3, 3, 1) [(29, 220, 291, 109, 0), (28, 128, 42, 272, 0), (19, 325, 106, 488, 0), (7, 368, 422, 352, 0), (4, 71, 47, 173, 0), (4, 92, 295, 410, 0)] := by
  apply certificate
  decide +kernel

#print axioms bound_601

end FermatHigher
