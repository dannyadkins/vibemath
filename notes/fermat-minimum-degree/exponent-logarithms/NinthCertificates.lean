import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

namespace FermatNinth

abbrev Block := ℕ × ℕ × ℕ
abbrev Row := ℕ × ℕ
def dot (r : Row) (x y : ℕ) := r.1*x + r.2*y

/-- The first coordinate counts units of six degrees.
Each permitted block has an arbitrary natural multiplicity. -/
inductive Total : List Block → ℕ → ℕ → ℕ → Prop
  | nil : Total [] 0 0 0
  | cons {l : List Block} {cost x y : ℕ} (b : Block) (n : ℕ) (t : Total l cost x y) :
    Total (b::l) (n*b.1+cost) (n*b.2.1+x) (n*b.2.2+y)

def Bound (p N : ℕ) (l : List Block) : Prop :=
  ∀ d x y, Total l d x y → x ≡ 0 [MOD p] → y ≡ 0 [MOD p] → 0 < d → N ≤ d

/-- A row of the negative inverse matrix recovers a multiplicity. -/
theorem recover {p a b x y : ℕ} {f g : Block} {r : Row}
    (small : a < p)
    (ha : dot r f.2.1 f.2.2 + 1 ≡ 0 [MOD p])
    (hb : dot r g.2.1 g.2.2 ≡ 0 [MOD p])
    (hx : a*f.2.1 + (b*g.2.1 + x) ≡ 0 [MOD p])
    (hy : a*f.2.2 + (b*g.2.2 + y) ≡ 0 [MOD p]) :
    dot r x y % p = a := by
  have h := ((hx.mul_left r.1).add (hy.mul_left r.2)).add (Nat.ModEq.refl a)
  have h' : a*(dot r f.2.1 f.2.2 + 1) + b*dot r g.2.1 g.2.2 + dot r x y ≡ a [MOD p] := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h
    unfold dot
    convert h using 1
    ring
  have z := (ha.mul_left a).add (hb.mul_left b)
  simp only [Nat.mul_zero, Nat.add_zero] at z
  have q : dot r x y ≡ a [MOD p] :=
    Nat.ModEq.add_left_cancel z (by rw [Nat.zero_add]; exact h')
  exact Eq.trans q (Nat.mod_eq_of_lt small)

def test (p N : ℕ) (f g : Block) (r s : Row) : List Block → ℕ → ℕ → ℕ → Bool
  | [], cap, X, Y =>
    let cost := (dot r X Y % p)*f.1 + (dot s X Y % p)*g.1
    decide (cap < cost ∨ (cap + 1 = N ∧ cost = 0))
  | b::l, cap, X, Y =>
    decide (0 < b.1) &&
      (List.range (cap/b.1+1)).all fun n =>
        test p N f g r s l (cap-n*b.1) (n*b.2.1+X) (n*b.2.2+Y)

theorem test_ok {p N : ℕ} {f g : Block} {r s : Row}
    {l : List Block} {cap X Y d x y : ℕ}
    (t : Total l d x y) (limit : cap < N)
    (h : test p N f g r s l cap X Y = true)
    (left : ℕ) (hx : dot r (x+X) (y+Y) % p * f.1 +
      dot s (x+X) (y+Y) % p * g.1 = left)
    (small : left + d ≤ cap) : cap + 1 = N ∧ left + d = 0 := by
  induction t generalizing cap X Y with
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

theorem certificate {p N : ℕ} {f g : Block} {l : List Block} {r s : Row}
    (ok : 0 < N ∧ N ≤ p ∧ 0 < f.1 ∧ 0 < g.1 ∧
      dot r f.2.1 f.2.2 + 1 ≡ 0 [MOD p] ∧ dot r g.2.1 g.2.2 ≡ 0 [MOD p] ∧
      dot s g.2.1 g.2.2 + 1 ≡ 0 [MOD p] ∧ dot s f.2.1 f.2.2 ≡ 0 [MOD p] ∧
      test p N f g r s l (N-1) 0 0 = true) :
    Bound p N (f::g::l) := by
  obtain ⟨_,_,hf,hg,rf,rg,sg,sf,h⟩ := ok
  intro d x y t hx hy pos
  cases t with
  | cons _ a t' =>
    cases t' with
    | cons _ b t'' =>
      by_contra! bad
      have ma := Nat.le_mul_of_pos_right a hf
      have mb := Nat.le_mul_of_pos_right b hg
      have ha := recover (a:=a) (b:=b) (by omega) rf rg hx hy
      have hb := recover (a:=b) (b:=a) (by omega) sg sf
        (by rw [Nat.add_left_comm]; exact hx) (by rw [Nat.add_left_comm]; exact hy)
      have res := test_ok t'' (by omega) h (a*f.1+b*g.1)
        (by simp only [Nat.add_zero, ha, hb]) (by omega)
      omega

#print axioms certificate

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem bound_61 : Bound 61 9 [(1, 11, 55), (1, 57, 15), (2, 24, 56), (2, 13, 28), (3, 17, 29)] := by
  apply certificate (r := (57, 3)) (s := (35, 54))
  decide +kernel

#print axioms bound_61


theorem bound_79 : Bound 79 12 [(1, 24, 61), (1, 30, 73), (2, 4, 18), (7, 76, 24)] := by
  apply certificate (r := (6, 30)) (s := (61, 55))
  decide +kernel

#print axioms bound_79


theorem bound_97 : Bound 97 15 [(1, 1, 29), (1, 14, 95), (1, 94, 69), (5, 41, 29), (7, 44, 69)] := by
  apply certificate (r := (29, 9)) (s := (81, 34))
  decide +kernel

#print axioms bound_97


theorem bound_109 : Bound 109 17 [(1, 34, 73), (3, 75, 3), (13, 0, 33)] := by
  apply certificate (r := (58, 76)) (s := (42, 76))
  decide +kernel

#print axioms bound_109


theorem bound_113 : Bound 113 18 [(1, 24, 65), (8, 0, 64), (9, 89, 97)] := by
  apply certificate (r := (80, 0)) (s := (60, 30))
  decide +kernel

#print axioms bound_113


theorem bound_151 : Bound 151 24 [(1, 31, 150), (1, 67, 75), (1, 29, 60), (3, 25, 17), (4, 47, 3), (14, 103, 148)] := by
  apply certificate (r := (22, 79)) (s := (107, 146))
  decide +kernel

#print axioms bound_151


theorem bound_179 : Bound 179 29 [(1, 87, 169), (1, 119, 153), (2, 118, 70), (24, 126, 155)] := by
  apply certificate (r := (13, 149)) (s := (174, 46))
  decide +kernel

#print axioms bound_179


theorem bound_191 : Bound 191 31 [(1, 79, 17), (1, 85, 178), (6, 79, 47), (23, 139, 140)] := by
  apply certificate (r := (88, 164)) (s := (71, 97))
  decide +kernel

#print axioms bound_191


theorem bound_223 : Bound 223 36 [(1, 181, 78), (1, 46, 5), (4, 88, 137), (4, 114, 32), (7, 1, 129), (19, 16, 65)] := by
  apply certificate (r := (160, 89)) (s := (180, 217))
  decide +kernel

#print axioms bound_223


theorem bound_227 : Bound 227 37 [(1, 41, 64), (1, 10, 27), (3, 217, 20), (6, 167, 33), (8, 63, 69), (17, 142, 177)] := by
  apply certificate (r := (190, 123)) (s := (197, 154))
  decide +kernel

#print axioms bound_227


theorem bound_229 : Bound 229 37 [(1, 129, 44), (3, 20, 0), (7, 140, 48), (9, 44, 54), (17, 125, 83)] := by
  apply certificate (r := (0, 26)) (s := (103, 130))
  decide +kernel

#print axioms bound_229


theorem bound_269 : Bound 269 44 [(1, 171, 138), (1, 99, 120), (42, 268, 11)] := by
  apply certificate (r := (80, 203)) (s := (177, 114))
  decide +kernel

#print axioms bound_269


theorem bound_281 : Bound 281 46 [(1, 143, 215), (5, 182, 82), (9, 157, 241), (31, 80, 24)] := by
  apply certificate (r := (272, 253)) (s := (75, 22))
  decide +kernel

#print axioms bound_281


theorem bound_359 : Bound 359 59 [(1, 305, 258), (1, 33, 140), (1, 246, 54), (27, 342, 59), (29, 151, 207)] := by
  apply certificate (r := (16, 27)) (s := (309, 240))
  decide +kernel

#print axioms bound_359


theorem bound_367 : Bound 367 60 [(1, 93, 310), (2, 248, 317), (2, 148, 268), (4, 278, 280), (51, 334, 293)] := by
  apply certificate (r := (353, 48)) (s := (60, 349))
  decide +kernel

#print axioms bound_367


theorem bound_373 : Bound 373 61 [(1, 162, 218), (1, 188, 213), (3, 129, 108), (22, 43, 298), (34, 224, 282)] := by
  apply certificate (r := (7, 260)) (s := (238, 268))
  decide +kernel

#print axioms bound_373


theorem bound_431 : Bound 431 71 [(1, 316, 72), (3, 400, 320), (4, 328, 36), (5, 20, 169), (14, 320, 124), (16, 309, 288), (28, 31, 284)] := by
  apply certificate (r := (82, 113)) (s := (391, 415))
  decide +kernel

#print axioms bound_431


theorem bound_439 : Bound 439 72 [(4, 315, 140), (4, 166, 243), (6, 413, 27), (8, 309, 396), (50, 114, 72)] := by
  apply certificate (r := (289, 303)) (s := (81, 147))
  decide +kernel

#print axioms bound_439


theorem bound_443 : Bound 443 73 [(1, 325, 210), (2, 301, 32), (5, 28, 360), (26, 82, 330), (38, 268, 187)] := by
  apply certificate (r := (410, 435)) (s := (355, 94))
  decide +kernel

#print axioms bound_443


theorem bound_449 : Bound 449 74 [(1, 322, 125), (3, 413, 327), (9, 192, 162), (61, 420, 284)] := by
  apply certificate (r := (325, 147)) (s := (425, 342))
  decide +kernel

#print axioms bound_449


theorem bound_479 : Bound 479 79 [(1, 417, 40), (2, 367, 410), (4, 390, 114), (8, 206, 307), (64, 57, 87)] := by
  apply certificate (r := (159, 450)) (s := (113, 247))
  decide +kernel

#print axioms bound_479


theorem bound_499 : Bound 499 82 [(1, 88, 206), (2, 290, 396), (7, 405, 237), (11, 127, 429), (16, 282, 332), (45, 305, 396)] := by
  apply certificate (r := (62, 5)) (s := (124, 291))
  decide +kernel

#print axioms bound_499


theorem bound_521 : Bound 521 86 [(1, 271, 366), (1, 15, 123), (1, 480, 200), (36, 165, 472), (47, 111, 402)] := by
  apply certificate (r := (414, 102)) (s := (509, 137))
  decide +kernel

#print axioms bound_521


theorem bound_563 : Bound 563 93 [(1, 33, 300), (2, 353, 519), (7, 430, 263), (83, 310, 44)] := by
  apply certificate (r := (106, 313)) (s := (518, 202))
  decide +kernel

#print axioms bound_563


theorem bound_571 : Bound 571 94 [(1, 241, 479), (1, 459, 514), (4, 353, 407), (4, 203, 363), (23, 457, 317), (61, 0, 204)] := by
  apply certificate (r := (541, 89)) (s := (379, 217))
  decide +kernel

#print axioms bound_571


theorem bound_599 : Bound 599 99 [(2, 489, 512), (2, 328, 592), (7, 317, 484), (9, 323, 493), (79, 340, 315)] := by
  apply certificate (r := (306, 219)) (s := (561, 530))
  decide +kernel

#print axioms bound_599

/- Irregular exponents, see irregular_four.py -/

theorem bound_59 : Bound 59 9 [(1, 24, 2), (1, 45, 19), (1, 17, 4), (4, 50, 28)] := by
  apply certificate (r := (23, 48)) (s := (10, 57))
  decide +kernel

#print axioms bound_59

theorem bound_101 : Bound 101 16 [(1, 18, 94), (1, 81, 88), (3, 55, 95), (5, 53, 34), (6, 96, 93)] := by
  apply certificate (r := (24, 33)) (s := (57, 60))
  decide +kernel

#print axioms bound_101

theorem bound_103 : Bound 103 16 [(2, 39, 81), (3, 76, 48), (5, 69, 73), (6, 22, 4)] := by
  apply certificate (r := (43, 95)) (s := (24, 80))
  decide +kernel

#print axioms bound_103

theorem bound_233 : Bound 233 38 [(1, 1, 13), (1, 60, 109), (1, 45, 174), (35, 127, 170)] := by
  apply certificate (r := (71, 102)) (s := (92, 208))
  decide +kernel

#print axioms bound_233

theorem bound_257 : Bound 257 42 [(2, 113, 190), (3, 188, 137), (3, 7, 55), (5, 221, 44), (5, 228, 238), (24, 14, 107)] := by
  apply certificate (r := (34, 19)) (s := (11, 195))
  decide +kernel

#print axioms bound_257

theorem bound_263 : Bound 263 43 [(1, 209, 222), (2, 250, 235), (2, 9, 215), (6, 262, 163), (6, 53, 232), (7, 121, 99), (19, 148, 149)] := by
  apply certificate (r := (241, 29)) (s := (51, 183))
  decide +kernel

#print axioms bound_263

theorem bound_283 : Bound 283 46 [(9, 146, 106), (10, 235, 58), (13, 92, 80), (14, 93, 39)] := by
  apply certificate (r := (184, 123)) (s := (259, 268))
  decide +kernel

#print axioms bound_283

theorem bound_307 : Bound 307 50 [(1, 68, 226), (10, 243, 207), (12, 173, 247), (27, 130, 241)] := by
  apply certificate (r := (270, 257)) (s := (119, 62))
  decide +kernel

#print axioms bound_307

theorem bound_347 : Bound 347 57 [(2, 246, 5), (3, 151, 14), (4, 129, 250), (5, 199, 47), (6, 77, 273), (37, 239, 105)] := by
  apply certificate (r := (56, 90)) (s := (327, 290))
  decide +kernel

#print axioms bound_347

theorem bound_353 : Bound 353 58 [(1, 341, 218), (1, 105, 119), (13, 284, 257), (43, 329, 112)] := by
  apply certificate (r := (6, 57)) (s := (78, 299))
  decide +kernel

#print axioms bound_353

end FermatNinth
