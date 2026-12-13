import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Abstract integral steps of the tropical torus proof.
The common group for the fan argument is the direct sum of the cells and
columns.  The hypotheses below describe only the diagonal needed to
correct one chosen ordinary filling. -/
namespace IntegralTori

section Filling
variable {A : Type*} [AddCommGroup A]
variable (h v : A →+ A) (L : ℕ → AddSubgroup A)
variable (comm : ∀ z, h (v z) = v (h z))
variable (sq : ∀ z, h (h z) = 0)

include comm sq in
/-- The ordinary filling x at level k can be corrected to an incident
one with the same boundary.  The bottom is indexed by the number of
remaining columns.  'next' uses coface homology.  'back' uses the
positive-degree exactness of the polynomial complex. -/
theorem adjust
    (last : ∀ x ∈ L 0, v x = 0)
    (next : ∀ k, ∀ x ∈ L (k+1), h (v x) = 0 → ∃ y ∈ L k, h y = v x)
    (back : ∀ k, ∀ y ∈ L k, v y = 0 → ∃ w, h w ∈ L (k+1) ∧ v w = y)
    (vv : ∀ x, v (v x) = 0)
    (k : ℕ) (x : A) (hx : x ∈ L k) (hz : v (h x) = 0) :
    ∃ u ∈ L k, h u = h x ∧ v u = 0 := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, rfl, last _ hx⟩
  | succ k ih =>
    obtain ⟨y, hy, hxy⟩ := next k x hx ((comm x).trans hz)
    obtain ⟨u, hu, eq, vu⟩ := ih y hy (by rw [hxy, vv])
    obtain ⟨w, hw, vw⟩ := back k u hu vu
    refine ⟨x - h w, (L (k+1)).sub_mem hx hw, ?_, ?_⟩
    · rw [map_sub, sq, sub_zero]
    · rw [map_sub, ← comm w, vw, eq, hxy, sub_self]

end Filling

section IntegralStep
variable {A : Type*} [AddCommGroup A]

/-- Differences in two directions when a diagonal segment is allowed. -/
theorem exchange (xj xij yi yij x0 y0 : A)
    (mi : xij - xj = 0) (mj : yij - yi = 0)
    (diag : (xij + yij) - (x0 + y0) = 0) :
    (xj - x0) + (yi - y0) = 0 := by
  rw [← sub_eq_zero.mp mi, ← sub_eq_zero.mp mj]
  calc
    _ = (xij + yij) - (x0 + y0) := by abel
    _ = 0 := diag

/-- The square term in the endpoint quotient. -/
theorem square (D E : A →+ A) (x y : A)
    (comm : ∀ a, D (E a) = E (D a))
    (diag : D x + E y = 0) (own : D y = 0) :
    D (D x) = 0 := by
  have eq := congrArg D diag
  rw [map_add, comm, own, map_zero, map_zero, add_zero] at eq
  exact eq

/-- Upward correction in the connecting obstruction is unnecessary
when the target is torsion-free. -/
theorem saturated (B : Type*) [AddCommGroup B] (f : A →+ B)
    (free : ∀ n : ℕ, 0 < n → ∀ b : B, n • b = 0 → b = 0)
    (a : A) (n : ℕ) (pos : 0 < n) (h : f (n • a) = 0) : f a = 0 := by
  rw [map_nsmul] at h
  exact free n pos (f a) h

/-- If an obstruction can both be divided and cancelled, taking the
quotient modulo m leaves no obstruction on the two adjacent groups. -/
theorem finite_coeff (m : ℕ) (onto : Function.Surjective fun x : A => m • x)
    (inj : Function.Injective fun x : A => m • x) :
    (∀ x : A, ∃ y, x = m • y) ∧ (∀ x : A, m • x = 0 → x = 0) := by
  constructor
  · intro x
    obtain ⟨y, h⟩ := onto x
    exact ⟨y, h.symm⟩
  · intro x h
    exact inj (h.trans (smul_zero m).symm)
end IntegralStep

section Polynomial
variable {R : Type*} [CommRing R]

def geometric (T : R) : ℕ → R
  | 0 => 0
  | n + 1 => geometric T n + T^n

def second (T : R) : ℕ → R
  | 0 => 0
  | n + 1 => second T n + geometric T n

theorem geom_identity (T : R) (n : ℕ) :
    T^n = 1 + (T-1)*geometric T n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric, pow_succ, ih]
    ring

theorem second_identity (T : R) (n : ℕ) :
    geometric T n = (n : R) + (T-1)*second T n := by
  induction n with
  | zero => simp [geometric,second]
  | succ n ih =>
    rw [geometric,second,geom_identity T n,ih,Nat.cast_succ]
    ring

/-- Exact one-coordinate replacement used by the segment construction. -/
theorem remainder (T F G : R) (D : ℕ) :
    T^D * (F+(T-1)*G) = F+(T-1)*(G+(D : R)*F) +
       (T-1)^2*(second T D * F + geometric T D * G) := by
  rw [geom_identity T D, second_identity T D]
  ring

/-- A square-zero monomial block in dimension four, D=6. -/
theorem bernoulli_four (a b c d : R) (A : a*a=0) (B : b*b=0)
    (C : c*c=0) (D : d*d=0) :
    ((1+6*a)*(1+6*b)*(1+6*c)*(1+6*d)-1) *
      (1-3*(a+b+c+d)+6*(a*b+a*c+a*d+b*c+b*d+c*d)) = 6*(a+b+c+d) := by
  have ha : a^2=0 := by simpa [pow_two] using A
  have hb : b^2=0 := by simpa [pow_two] using B
  have hc : c^2=0 := by simpa [pow_two] using C
  have hd : d^2=0 := by simpa [pow_two] using D
  ring_nf
  simp only [ha,hb,hc,hd,mul_zero,zero_mul,add_zero,sub_zero]
end Polynomial

section Lefschetz
variable {A : Type*} [AddCommGroup A]

def raiseBy (T : A →+ A) (x : A) : ℕ → A
  | 0 => x
  | n+1 => T (raiseBy T x n)

variable (T D : A →+ A)
variable (sign : (∀ x, D (T x) = T (D x)) ∨ (∀ x, D (T x) = -T (D x)))

include sign in
theorem through_power (n : ℕ) :
    (∀ x, D (raiseBy T x n) = raiseBy T (D x) n) ∨
    (∀ x, D (raiseBy T x n) = - raiseBy T (D x) n) := by
  induction n with
  | zero => exact Or.inl fun _ => rfl
  | succ n ih =>
    rcases sign with s | s <;> rcases ih with h | h
    · left; intro x; rw [raiseBy, s, h, raiseBy]
    · right; intro x; rw [raiseBy, s, h, map_neg, raiseBy]
    · right; intro x; rw [raiseBy, s, h, raiseBy]
    · left; intro x; rw [raiseBy, s, h, map_neg, neg_neg, raiseBy]

theorem raise_zero (x : A) {a b : ℕ} (le : a ≤ b)
    (h : raiseBy T x a = 0) : raiseBy T x b = 0 := by
  induction b, le using Nat.le_induction with
  | base => exact h
  | succ b _ ih => rw [raiseBy, ih, map_zero]

include sign in
theorem power_zero (x : A) (n : ℕ) :
    D (raiseBy T x n) = 0 ↔ raiseBy T (D x) n = 0 := by
  rcases through_power T D sign n with h | h
  · rw [h]
  · rw [h, neg_eq_zero]

variable (W : ℤ → AddSubgroup A)
variable (degree : ∀ i : ℤ, ∀ x ∈ W i, T x ∈ W (i+2))
include degree in
theorem raised_weight (i : ℤ) (x : A) (hx : x ∈ W i) (n : ℕ) :
    raiseBy T x n ∈ W (i+2*(n:ℤ)) := by
  induction n with
  | zero => simpa [raiseBy] using hx
  | succ n ih =>
    rw [raiseBy, show i+2*((n+1:ℕ):ℤ) = (i+2*(n:ℤ))+2 by omega]
    exact degree _ _ ih

include degree sign in
/-- Weight is centered at zero. The two Lefschetz assumptions are
injectivity and surjectivity of each full power. The lowering operator
need not square to zero. The proof also covers the anticommuting sign. -/
theorem negative_weight
    (B : ℕ) (bounded : ∀ i : ℤ, i < -(B:ℤ) → ∀ x ∈ W i, x = 0)
    (inj : ∀ n : ℕ, ∀ x ∈ W (-(n:ℤ)), raiseBy T x n = 0 → x = 0)
    (onto : ∀ n : ℕ, ∀ x ∈ W (n:ℤ), ∃ y ∈ W (-(n:ℤ)), raiseBy T y n = x)
    (e : ℤ) (pos : 0 < e) (lower : ∀ i : ℤ, ∀ x ∈ W i, D x ∈ W (i-e)) :
    ∀ i : ℤ, ∀ x ∈ W i, D x = 0 := by
  suffices ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) - B → ∀ x ∈ W i, D x = 0 by
    intro i x hx
    exact this (i+(B:ℤ)+1).toNat i (by omega) x hx
  intro k
  induction k with
  | zero =>
    intro i h x hx
    rw [bounded i (by omega) x hx, map_zero]
  | succ k ih =>
    intro i h x hx
    by_cases hi : 0 < i
    · let n := i.toNat
      have he : i = (n:ℤ) := by unfold n; omega
      obtain ⟨y, hy, eq⟩ := onto n x (he ▸ hx)
      rw [← eq, power_zero T D sign, ih _ (by omega) y hy]
      exact raise_zero T 0 (Nat.zero_le _) rfl
    · let n := (1-i).toNat
      let m := (e-i).toNat
      have hn : (n:ℤ) = 1-i := by unfold n; omega
      have hm : (m:ℤ) = e-i := by unfold m; omega
      have ht := raised_weight T W degree i x hx n
      rw [show i+2*(n:ℤ) = ((n+1:ℕ):ℤ) by omega] at ht
      obtain ⟨y, hy, eq⟩ := onto (n+1) _ ht
      apply inj m (D x)
      · rw [show -(m:ℤ) = i-e by omega]
        exact lower i x hx
      · apply raise_zero T (D x) (show n ≤ m by omega)
        rw [← power_zero T D sign, ← eq, power_zero T D sign, ih _ (by omega) y hy]
        exact raise_zero T 0 (Nat.zero_le _) rfl
end Lefschetz

section FirstPage
variable {A : Type*} [AddCommGroup A]

/-- A full Lefschetz power carrying one weight isomorphically onto its
opposite gives surjectivity on cycles and detects boundaries, as used
on page two. No choice of splittings of homology enters. -/
theorem pass_homology (L D : A →+ A) (U V : AddSubgroup A)
    (maps : ∀ x ∈ U, L x ∈ V)
    (onto : ∀ y ∈ V, ∃ x ∈ U, L x = y)
    (inj : ∀ x ∈ U, L x = 0 → x = 0)
    (same : ∀ x ∈ U, D x ∈ U)
    (sign : (∀ x, D (L x) = L (D x)) ∨ (∀ x, D (L x) = -L (D x))) :
    (∀ x ∈ U, D x = 0 → L x ∈ V ∧ D (L x) = 0) ∧
    (∀ y ∈ V, D y = 0 → ∃ x ∈ U, L x = y ∧ D x = 0) ∧
    (∀ x ∈ U, (∃ y ∈ V, L x = D y) ↔ ∃ z ∈ U, x = D z) := by
  have cyc : ∀ x, D (L x) = 0 ↔ L (D x) = 0 := by
    intro x
    rcases sign with h | h
    · rw [h]
    · rw [h, neg_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx z
    exact ⟨maps _ hx, (cyc x).2 (by rw [z, map_zero])⟩
  · intro y hy z
    obtain ⟨x,hx,eq⟩ := onto y hy
    exact ⟨x,hx,eq,inj _ (same x hx) ((cyc x).1 (by rw [eq,z]))⟩
  · intro x hx
    constructor
    · rintro ⟨y,hy,eq⟩
      obtain ⟨z,hz,rfl⟩ := onto y hy
      rcases sign with h | h
      · refine ⟨z,hz,sub_eq_zero.mp (inj _ (U.sub_mem hx (same z hz)) ?_)⟩
        rw [map_sub,eq,h,sub_self]
      · refine ⟨-z,U.neg_mem hz,sub_eq_zero.mp (inj _ (U.sub_mem hx (same _ (U.neg_mem hz))) ?_)⟩
        rw [map_sub,eq,h,map_neg,map_neg,sub_self]
    · rintro ⟨z,hz,rfl⟩
      rcases sign with h | h
      · exact ⟨L z,maps z hz,(h z).symm⟩
      · exact ⟨-(L z),V.neg_mem (maps z hz),by rw [map_neg,h,neg_neg]⟩
end FirstPage

end IntegralTori
#print axioms IntegralTori.adjust
#print axioms IntegralTori.exchange
#print axioms IntegralTori.square
#print axioms IntegralTori.saturated
#print axioms IntegralTori.finite_coeff
#print axioms IntegralTori.geom_identity
#print axioms IntegralTori.second_identity
#print axioms IntegralTori.remainder
#print axioms IntegralTori.bernoulli_four
#print axioms IntegralTori.negative_weight
#print axioms IntegralTori.pass_homology
