import frey_mazur.formal.Values

set_option autoImplicit false
noncomputable section
namespace Coleman.IntegralForm
open AV Reduction Period Matrix
open scoped Matrix
variable {r n m : ℕ}

def frac (n : ℕ) (z : ℤ) : Values.W := (↑((z : ℝ) / n) : UnitAddCircle)

theorem frac_eq (hn : 0 < n) (z : ℤ) : frac n z = Values.embed hn (z : ZMod n) := by
  let _ := NeZero.of_gt hn
  exact (ZMod.toAddCircle_intCast z).symm

theorem frac_add (hn : 0 < n) (x y : ℤ) :
    frac n (x+y) = frac n x + frac n y := by
  rw [frac_eq hn,frac_eq hn,frac_eq hn,Int.cast_add,map_add]

theorem frac_neg (hn : 0 < n) (x : ℤ) : frac n (-x) = -frac n x := by
  rw [frac_eq hn,frac_eq hn,Int.cast_neg,map_neg]

theorem frac_mul (hm : 0 < m) (n : ℕ) (z : ℤ) :
    frac (m*n) (m • z) = frac n z := by
  rw [frac,frac,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]

theorem sep {x y : ℤ} (N : ℕ) (e : ∀ p : ℕ, p.Prime → N < p → frac p x = frac p y) :
    x = y := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max N (x-y).natAbs + 1)
  have h := e p prime (by omega)
  rw [frac_eq prime.pos,frac_eq prime.pos,(Values.inj prime.pos).eq_iff] at h
  by_contra ne
  have dv : (p : ℤ) ∣ x-y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [Int.cast_sub,h,sub_self])
  have k := Int.natAbs_le_of_dvd_ne_zero dv (sub_ne_zero.mpr ne)
  rw [Int.natAbs_natCast] at k
  omega

def form (M : Rect r r) (x y : Λ r) := x ⬝ᵥ (M *ᵥ y)

theorem skew {M : Rect r r} (h : Mᵀ = -M) (x y : Λ r) :
    form M x y = -form M y x := by
  unfold form
  rw [← Matrix.dotProduct_transpose_mulVec M y x,h,neg_mulVec,dotProduct_neg]

theorem add (M : Rect r r) (x y z : Λ r) :
    form M x (y+z) = form M x y + form M x z := by
  unfold form
  rw [mulVec_add,dotProduct_add]

theorem mul (M : Rect r r) (m : ℕ) (x y : Λ r) :
    form M x (m • y) = m • form M x y := by
  unfold form
  rw [mulVec_smul,dotProduct_smul]

theorem cast (M : Rect r r) (x y : Λ r) (n : ℕ) :
    (form M x y : ZMod n) =
      reduce n x ⬝ᵥ (((Int.castRingHom (ZMod n)).mapMatrix M) *ᵥ reduce n y) := by
  have eq : reduce n (M *ᵥ y) = ((Int.castRingHom (ZMod n)).mapMatrix M) *ᵥ reduce n y :=
    funext (RingHom.map_mulVec (Int.castRingHom (ZMod n)) M y)
  rw [← eq]
  simp only [form,dotProduct,Int.cast_sum,Int.cast_mul]
  rfl

theorem well (M : Rect r r) (hn : 0 < n) {x y z w : Λ r}
    (h : reduce n x = reduce n y) (k : reduce n z = reduce n w) :
    frac n (form M x z) = frac n (form M y w) := by
  rw [frac_eq hn,frac_eq hn,cast,cast,h,k]

theorem ann (M : Rect r r) (hn : 0 < n) {y : Λ r} (h : ∀ x, frac n (form M x y) = 0) :
    reduce n (M.det.natAbs • y) = 0 := by
  have zero : reduce n (M *ᵥ y) = 0 := by
    funext i
    have k := h (Pi.single i 1)
    rw [form,single_dotProduct,one_mul,frac_eq hn,map_eq_zero_iff _ (Values.inj hn)] at k
    exact k
  have z : reduce n (M.det • y) = 0 := by
    have e : reduce n (M.adjugate *ᵥ (M *ᵥ y)) =
        ((Int.castRingHom (ZMod n)).mapMatrix M.adjugate) *ᵥ reduce n (M *ᵥ y) :=
      funext (RingHom.map_mulVec (Int.castRingHom (ZMod n)) M.adjugate (M *ᵥ y))
    rwa [zero,mulVec_zero,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at e
  rw [← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 M.det with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e,neg_smul,map_neg,z,neg_zero]

#print axioms sep
#print axioms well
#print axioms ann
end Coleman.IntegralForm
end
