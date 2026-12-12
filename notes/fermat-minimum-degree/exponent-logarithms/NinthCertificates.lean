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

-- Calibrated rows above 1000
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

theorem large_1009 : Bound 1009 167 [(1, 266, 443), (2, 843, 414), (141, 812, 338), (19, 811, 935), (4, 295, 897)] := by
  apply certificate (r := (235, 918)) (s := (565, 73))
  decide +kernel

#print axioms large_1009

theorem large_1021 : Bound 1021 169 [(14, 833, 0), (1, 0, 1), (55, 664, 0), (53, 266, 0), (47, 279, 0)] := by
  apply certificate (r := (668, 0)) (s := (0, 1020))
  decide +kernel

#print axioms large_1021

theorem large_1051 : Bound 1051 174 [(1, 887, 612), (11, 727, 424), (88, 470, 827), (50, 772, 124), (24, 297, 115)] := by
  apply certificate (r := (840, 979)) (s := (136, 270))
  decide +kernel

#print axioms large_1051

theorem large_1063 : Bound 1063 176 [(1, 598, 0), (1, 0, 1), (175, 465, 0)] := by
  apply certificate (r := (1047, 0)) (s := (0, 1062))
  decide +kernel

#print axioms large_1063

theorem large_1069 : Bound 1069 177 [(1, 586, 511), (8, 228, 474), (144, 224, 724), (24, 31, 429)] := by
  apply certificate (r := (1026, 156)) (s := (856, 443))
  decide +kernel

#print axioms large_1069

theorem large_1087 : Bound 1087 180 [(2, 302, 638), (6, 360, 55), (58, 648, 319), (49, 915, 819), (40, 692, 730), (17, 995, 460), (8, 436, 240)] := by
  apply certificate (r := (305, 1067)) (s := (810, 983))
  decide +kernel

#print axioms large_1087

theorem large_1171 : Bound 1171 194 [(3, 519, 291), (3, 740, 1107), (83, 371, 929), (71, 85, 183), (31, 784, 298), (3, 1014, 705)] := by
  apply certificate (r := (801, 845)) (s := (989, 1061))
  decide +kernel

#print axioms large_1171

theorem large_1231 : Bound 1231 204 [(1, 556, 199), (2, 340, 932), (101, 220, 1071), (69, 285, 813), (17, 254, 613), (8, 791, 589), (5, 691, 508)] := by
  apply certificate (r := (770, 855)) (s := (953, 919))
  decide +kernel

#print axioms large_1231

theorem large_1249 : Bound 1249 207 [(2, 106, 341), (9, 1054, 985), (161, 1180, 765), (24, 539, 538), (11, 868, 1118)] := by
  apply certificate (r := (335, 79)) (s := (797, 613))
  decide +kernel

#print axioms large_1249

theorem large_1321 : Bound 1321 219 [(1, 49, 1005), (3, 237, 1036), (198, 693, 575), (12, 678, 768), (5, 985, 579)] := by
  apply certificate (r := (51, 543)) (s := (597, 172))
  decide +kernel

#print axioms large_1321

theorem large_1399 : Bound 1399 232 [(1, 1183, 727), (5, 23, 79), (182, 1213, 135), (36, 950, 32), (8, 828, 426)] := by
  apply certificate (r := (730, 850)) (s := (773, 501))
  decide +kernel

#print axioms large_1399

theorem large_1423 : Bound 1423 236 [(4, 107, 104), (5, 281, 1291), (199, 515, 767), (22, 288, 917), (6, 232, 1190)] := by
  apply certificate (r := (960, 750)) (s := (627, 1421))
  decide +kernel

#print axioms large_1423

theorem large_1447 : Bound 1447 240 [(3, 566, 1420), (3, 1168, 465), (100, 608, 1046), (63, 242, 1022), (42, 576, 361), (17, 119, 473), (12, 1062, 1001)] := by
  apply certificate (r := (499, 10)) (s := (141, 1348))
  decide +kernel

#print axioms large_1447

theorem large_1453 : Bound 1453 241 [(1, 902, 798), (6, 3, 1014), (197, 385, 8), (23, 117, 757), (14, 46, 329)] := by
  apply certificate (r := (655, 587)) (s := (671, 1259))
  decide +kernel

#print axioms large_1453

theorem large_1459 : Bound 1459 242 [(3, 735, 0), (1, 0, 1), (172, 266, 0), (39, 240, 0), (28, 218, 0)] := by
  apply certificate (r := (663, 0)) (s := (0, 1458))
  decide +kernel

#print axioms large_1459

theorem large_1543 : Bound 1543 256 [(18, 1212, 575), (20, 728, 879), (115, 1397, 1410), (57, 1011, 321), (24, 607, 541), (22, 1217, 903)] := by
  apply certificate (r := (1439, 611)) (s := (951, 636))
  decide +kernel

#print axioms large_1543

theorem large_1549 : Bound 1549 257 [(1, 397, 700), (1, 932, 1094), (255, 220, 1304)] := by
  apply certificate (r := (873, 1315)) (s := (509, 103))
  decide +kernel

#print axioms large_1549

theorem large_1567 : Bound 1567 260 [(10, 1345, 1006), (20, 47, 1031), (97, 862, 596), (77, 482, 1133), (33, 253, 784), (23, 145, 151)] := by
  apply certificate (r := (285, 1133)) (s := (646, 884))
  decide +kernel

#print axioms large_1567

theorem large_1579 : Bound 1579 262 [(1, 179, 664), (3, 969, 1275), (185, 419, 1512), (57, 715, 1208), (16, 876, 78)] := by
  apply certificate (r := (995, 507)) (s := (1550, 53))
  decide +kernel

#print axioms large_1579

theorem large_1747 : Bound 1747 290 [(1, 1600, 1276), (2, 1327, 520), (141, 1483, 29), (99, 1680, 1400), (26, 1570, 955), (12, 1465, 1078), (9, 1357, 1730)] := by
  apply certificate (r := (1076, 1541)) (s := (343, 1295))
  decide +kernel

#print axioms large_1747

theorem large_1801 : Bound 1801 299 [(1, 786, 848), (4, 1082, 1457), (143, 1527, 1386), (108, 592, 670), (43, 1416, 1042)] := by
  apply certificate (r := (1451, 386)) (s := (1734, 695))
  decide +kernel

#print axioms large_1801

theorem large_1861 : Bound 1861 309 [(2, 750, 644), (9, 633, 1337), (165, 1003, 751), (75, 677, 1044), (32, 645, 383), (17, 1020, 1239), (9, 855, 185)] := by
  apply certificate (r := (1701, 929)) (s := (1295, 1607))
  decide +kernel

#print axioms large_1861

theorem large_1867 : Bound 1867 310 [(2, 1060, 0), (1, 0, 1), (283, 664, 0), (25, 143, 0)] := by
  apply certificate (r := (428, 0)) (s := (0, 1866))
  decide +kernel

#print axioms large_1867

theorem large_1999 : Bound 1999 332 [(4, 705, 0), (1, 0, 1), (207, 740, 0), (73, 1166, 0), (48, 1387, 0)] := by
  apply certificate (r := (224, 0)) (s := (0, 1998))
  decide +kernel

#print axioms large_1999

theorem large_2011 : Bound 2011 334 [(4, 1823, 665), (6, 94, 1784), (324, 94, 1573)] := by
  apply certificate (r := (489, 1239)) (s := (272, 467))
  decide +kernel

#print axioms large_2011

theorem large_2029 : Bound 2029 337 [(4, 770, 0), (1, 0, 1), (225, 1483, 0), (72, 1617, 0), (36, 188, 0)] := by
  apply certificate (r := (1473, 0)) (s := (0, 2028))
  decide +kernel

#print axioms large_2029

theorem large_2083 : Bound 2083 346 [(1, 1221, 1464), (5, 1162, 1772), (157, 1563, 1190), (121, 1143, 1203), (42, 413, 598), (20, 747, 22)] := by
  apply certificate (r := (133, 296)) (s := (1470, 1668))
  decide +kernel

#print axioms large_2083

theorem large_2161 : Bound 2161 359 [(1, 868, 835), (7, 588, 1913), (308, 776, 1860), (43, 2090, 1875)] := by
  apply certificate (r := (998, 1460)) (s := (2088, 829))
  decide +kernel

#print axioms large_2161

theorem large_2179 : Bound 2179 362 [(122, 2156, 0), (1, 0, 1), (240, 23, 0)] := by
  apply certificate (r := (379, 0)) (s := (0, 2178))
  decide +kernel

#print axioms large_2179

theorem large_2203 : Bound 2203 366 [(24, 940, 0), (1, 0, 1), (169, 1193, 0), (108, 152, 0), (37, 1236, 0), (28, 885, 0)] := by
  apply certificate (r := (532, 0)) (s := (0, 2202))
  decide +kernel

#print axioms large_2203

theorem large_2221 : Bound 2221 369 [(1, 1961, 1593), (9, 2096, 414), (192, 42, 409), (129, 887, 265), (38, 1677, 1761)] := by
  apply certificate (r := (1120, 424)) (s := (229, 273))
  decide +kernel

#print axioms large_2221

theorem large_2281 : Bound 2281 379 [(3, 1272, 0), (1, 0, 1), (376, 1009, 0)] := by
  apply certificate (r := (1379, 0)) (s := (0, 2280))
  decide +kernel

#print axioms large_2281

theorem large_2287 : Bound 2287 380 [(1, 2014, 1869), (2, 506, 999), (295, 1333, 1616), (80, 1204, 677), (2, 1804, 1700)] := by
  apply certificate (r := (1366, 700)) (s := (1311, 911))
  decide +kernel

#print axioms large_2287

theorem large_2341 : Bound 2341 389 [(1, 683, 228), (2, 988, 772), (305, 87, 283), (81, 583, 1058)] := by
  apply certificate (r := (170, 959)) (s := (1842, 581))
  decide +kernel

#print axioms large_2341

theorem large_2473 : Bound 2473 411 [(1, 1144, 886), (4, 2156, 1345), (301, 2461, 1369), (83, 519, 62), (22, 1139, 1284)] := by
  apply certificate (r := (150, 2444)) (s := (986, 1479))
  decide +kernel

#print axioms large_2473

theorem large_2521 : Bound 2521 419 [(1, 137, 2456), (2, 1391, 908), (184, 2492, 2364), (135, 2398, 1066), (54, 2349, 1528), (38, 411, 583), (5, 906, 1179)] := by
  apply certificate (r := (976, 1359)) (s := (714, 225))
  decide +kernel

#print axioms large_2521

theorem large_2593 : Bound 2593 431 [(16, 287, 1867), (17, 1298, 459), (324, 1398, 2559), (43, 1686, 2035), (31, 517, 859)] := by
  apply certificate (r := (1598, 571)) (s := (1087, 519))
  decide +kernel

#print axioms large_2593

theorem large_2617 : Bound 2617 435 [(1, 714, 2076), (11, 435, 274), (329, 2411, 1508), (81, 2054, 578), (13, 2237, 798)] := by
  apply certificate (r := (1381, 2287)) (s := (2125, 2166))
  decide +kernel

#print axioms large_2617

theorem large_2677 : Bound 2677 445 [(1, 791, 390), (2, 2666, 1618), (305, 206, 1444), (111, 2265, 396), (21, 1783, 2003), (5, 320, 2180)] := by
  apply certificate (r := (2029, 621)) (s := (1589, 120))
  decide +kernel

#print axioms large_2677

theorem large_2797 : Bound 2797 465 [(1, 2142, 2712), (2, 130, 237), (240, 992, 17), (159, 297, 2730), (41, 62, 2625), (22, 1971, 70)] := by
  apply certificate (r := (122, 771)) (s := (1755, 2271))
  decide +kernel

#print axioms large_2797

theorem large_2803 : Bound 2803 466 [(3, 1246, 2742), (8, 1053, 1543), (237, 620, 482), (128, 263, 2747), (56, 2647, 1802), (22, 2226, 1376), (12, 354, 520)] := by
  apply certificate (r := (2605, 275)) (s := (1331, 1317))
  decide +kernel

#print axioms large_2803

theorem large_2851 : Bound 2851 474 [(1, 2017, 2661), (4, 628, 2333), (184, 898, 93), (167, 497, 468), (118, 1662, 147)] := by
  apply certificate (r := (2375, 964)) (s := (2178, 2624))
  decide +kernel

#print axioms large_2851

theorem large_2887 : Bound 2887 480 [(3, 2089, 1949), (6, 2601, 650), (208, 550, 2705), (203, 1446, 10), (35, 1524, 2661), (25, 451, 686)] := by
  apply certificate (r := (2823, 1935)) (s := (1400, 274))
  decide +kernel

#print axioms large_2887

theorem large_3121 : Bound 3121 519 [(2, 1693, 771), (6, 1211, 348), (226, 1383, 3047), (157, 2689, 534), (86, 1031, 2662), (42, 1356, 2001)] := by
  apply certificate (r := (851, 2321)) (s := (2823, 1889))
  decide +kernel

#print axioms large_3121

theorem large_3163 : Bound 3163 526 [(6, 3155, 0), (1, 0, 1), (493, 1038, 0), (14, 1819, 0), (13, 314, 0)] := by
  apply certificate (r := (1977, 0)) (s := (0, 3162))
  decide +kernel

#print axioms large_3163

theorem large_3169 : Bound 3169 527 [(3, 242, 1236), (4, 236, 402), (258, 312, 2298), (159, 2174, 935), (103, 205, 1467)] := by
  apply certificate (r := (2408, 1172)) (s := (2056, 141))
  decide +kernel

#print axioms large_3169

theorem large_3217 : Bound 3217 535 [(4, 914, 3183), (32, 1722, 2246), (198, 973, 1647), (165, 2843, 2178), (103, 997, 1711), (33, 2202, 1903)] := by
  apply certificate (r := (2590, 1406)) (s := (996, 1985))
  decide +kernel

#print axioms large_3217

theorem large_3253 : Bound 3253 541 [(11, 413, 2264), (12, 1067, 3131), (282, 2731, 2203), (137, 269, 3056), (99, 2026, 2358)] := by
  apply certificate (r := (802, 2588)) (s := (2031, 858))
  decide +kernel

#print axioms large_3253

theorem large_3259 : Bound 3259 542 [(1, 1666, 2968), (10, 1342, 3235), (419, 482, 2641), (72, 2484, 19), (28, 3240, 3112), (12, 563, 1061)] := by
  apply certificate (r := (2659, 2299)) (s := (757, 2542))
  decide +kernel

#print axioms large_3259

theorem large_3307 : Bound 3307 550 [(52, 645, 0), (1, 0, 1), (312, 373, 0), (124, 2695, 0), (62, 2901, 0)] := by
  apply certificate (r := (605, 0)) (s := (0, 3306))
  decide +kernel

#print axioms large_3307

theorem large_3343 : Bound 3343 556 [(1, 2945, 1475), (2, 196, 2430), (272, 311, 674), (131, 2655, 2385), (74, 372, 2043), (42, 1868, 1038), (34, 1682, 3327)] := by
  apply certificate (r := (263, 386)) (s := (824, 2967))
  decide +kernel

#print axioms large_3343

theorem large_3361 : Bound 3361 559 [(17, 2193, 0), (1, 0, 1), (446, 2438, 0), (96, 2091, 0)] := by
  apply certificate (r := (3220, 0)) (s := (0, 3360))
  decide +kernel

#print axioms large_3361

theorem large_3673 : Bound 3673 611 [(4, 2694, 1726), (13, 3122, 1375), (290, 2555, 2809), (227, 3643, 1416), (77, 2678, 20)] := by
  apply certificate (r := (115, 2704)) (s := (3542, 1975))
  decide +kernel

#print axioms large_3673

theorem large_3769 : Bound 3769 627 [(1, 206, 1743), (6, 325, 3270), (586, 1802, 2286), (34, 1436, 239)] := by
  apply certificate (r := (2844, 2449)) (s := (3242, 3388))
  decide +kernel

#print axioms large_3769

theorem large_3877 : Bound 3877 645 [(1, 3536, 3600), (24, 3626, 1843), (482, 3567, 994), (103, 2782, 2734), (35, 1997, 2460)] := by
  apply certificate (r := (44, 3193)) (s := (867, 1578))
  decide +kernel

#print axioms large_3877

theorem large_3907 : Bound 3907 650 [(39, 2666, 0), (1, 0, 1), (507, 3824, 0), (54, 2003, 0), (50, 3228, 0)] := by
  apply certificate (r := (2909, 0)) (s := (0, 3906))
  decide +kernel

#print axioms large_3907

theorem large_3943 : Bound 3943 656 [(5, 3583, 1283), (18, 732, 2484), (603, 478, 923), (30, 3093, 3196)] := by
  apply certificate (r := (3201, 3114)) (s := (2323, 1079))
  decide +kernel

#print axioms large_3943

theorem large_4111 : Bound 4111 684 [(65, 2701, 0), (1, 0, 1), (235, 3561, 0), (156, 1415, 0), (124, 3724, 0), (104, 932, 0)] := by
  apply certificate (r := (2971, 0)) (s := (0, 4110))
  decide +kernel

#print axioms large_4111

theorem large_4153 : Bound 4153 691 [(2, 2772, 1511), (7, 61, 2547), (252, 3489, 146), (219, 775, 429), (149, 1896, 3087), (35, 778, 2841), (27, 2688, 1898)] := by
  apply certificate (r := (1569, 2374)) (s := (3863, 2412))
  decide +kernel

#print axioms large_4153

theorem large_4201 : Bound 4201 699 [(1, 1363, 910), (18, 77, 652), (456, 636, 2263), (89, 4031, 1121), (73, 1859, 1459), (62, 436, 1997)] := by
  apply certificate (r := (2419, 2646)) (s := (1482, 901))
  decide +kernel

#print axioms large_4201

theorem large_4327 : Bound 4327 720 [(6, 1202, 631), (6, 1938, 1081), (708, 1187, 2615)] := by
  apply certificate (r := (152, 3338)) (s := (3842, 149))
  decide +kernel

#print axioms large_4327

theorem large_4363 : Bound 4363 726 [(2, 1093, 1677), (3, 3366, 3141), (472, 3068, 8), (199, 570, 2694), (50, 629, 1206)] := by
  apply certificate (r := (4249, 3035)) (s := (1236, 2894))
  decide +kernel

#print axioms large_4363

theorem large_4423 : Bound 4423 736 [(1, 1085, 634), (3, 4352, 4170), (601, 1721, 1414), (52, 2745, 501), (45, 4150, 458), (34, 3639, 1669)] := by
  apply certificate (r := (780, 4309)) (s := (2077, 2494))
  decide +kernel

#print axioms large_4423

theorem large_4513 : Bound 4513 751 [(13, 4297, 48), (18, 2182, 4459), (299, 3190, 1852), (215, 4127, 701), (206, 4256, 1966)] := by
  apply certificate (r := (1576, 2673)) (s := (398, 1791))
  decide +kernel

#print axioms large_4513

theorem large_4549 : Bound 4549 757 [(1, 2473, 3254), (31, 1132, 2504), (417, 2869, 1194), (167, 2346, 1866), (78, 2528, 1122), (63, 2299, 3707)] := by
  apply certificate (r := (2184, 3707)) (s := (3077, 224))
  decide +kernel

#print axioms large_4549

theorem large_4567 : Bound 4567 760 [(1, 3804, 2771), (4, 3354, 4257), (616, 479, 2829), (56, 4541, 1164), (49, 3255, 2733), (34, 2835, 4514)] := by
  apply certificate (r := (350, 693)) (s := (1508, 2482))
  decide +kernel

#print axioms large_4567

theorem large_4603 : Bound 4603 766 [(3, 4515, 423), (15, 2453, 970), (541, 563, 4563), (95, 1746, 1714), (91, 3228, 2163), (21, 1304, 3976)] := by
  apply certificate (r := (114, 2483)) (s := (4335, 151))
  decide +kernel

#print axioms large_4603

theorem large_4651 : Bound 4651 774 [(3, 1767, 1763), (6, 1548, 2089), (675, 1777, 659), (59, 1505, 1287), (31, 2705, 3504)] := by
  apply certificate (r := (2073, 1307)) (s := (4460, 3096))
  decide +kernel

#print axioms large_4651

theorem large_4729 : Bound 4729 787 [(7, 2330, 656), (60, 2365, 1899), (475, 4576, 1763), (150, 827, 537), (95, 4089, 4603)] := by
  apply certificate (r := (2356, 4442)) (s := (1776, 3842))
  decide +kernel

#print axioms large_4729

theorem large_4759 : Bound 4759 792 [(2, 3766, 3207), (3, 569, 1345), (522, 3767, 3171), (125, 1349, 1346), (108, 1028, 1050), (32, 3798, 4158)] := by
  apply certificate (r := (2735, 1249)) (s := (3209, 2899))
  decide +kernel

#print axioms large_4759

end FermatNinth
