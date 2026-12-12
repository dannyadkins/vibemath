import frey_mazur.formal.Nodes

set_option autoImplicit false
noncomputable section
namespace Coleman.Cube
variable {F G P Q E : Type} [Field F] [Field G] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup E]

def factor (β : P → P → F) (x y : P) (k : ℕ) :=
  β (k • x + y) x * β (k • y) y / (β (k • y + x) y * β (k • x) x)

def term (β : P → P → F) (x y : P) : ℕ → F
  | 0 => 1
  | 1 => 1
  | k+2 => factor β x y (k+1) * (term β x y (k+1)) ^ 2 / term β x y k

theorem natural {β : P → P → F} {γ : Q → Q → G} (τ : F →+* G) (f : P →+ Q)
    (e : ∀ x y, τ (β x y) = γ (f x) (f y)) (x y : P) (k : ℕ) :
    τ (term β x y k) = term γ (f x) (f y) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [term]
  | one => simp [term]
  | more k h j =>
    simp only [term,map_div₀,map_mul,map_pow,h,j]
    simp [factor,e]

def quotient (r : E → F) (x y : E) (k : ℕ) :=
  r (k • x + y) * r (k • y) * r x / (r (k • y + x) * r (k • x) * r y)

theorem next (r : E → F) (hr : ∀ z, r z ≠ 0)
    (x y : E) (k : ℕ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (p : r ((k+2) • x + y) * r (k • x + y) = a * r ((k+1) • x + y)^2 * r x^2)
    (q : r ((k+2) • y) * r (k • y) = b * r ((k+1) • y)^2 * r y^2)
    (s : r ((k+2) • y + x) * r (k • y + x) = c * r ((k+1) • y + x)^2 * r y^2)
    (t : r ((k+2) • x) * r (k • x) = d * r ((k+1) • x)^2 * r x^2) :
    quotient r x y (k+2) =
      a*b/(c*d) * (quotient r x y (k+1))^2 / quotient r x y k := by
  rw [quotient,quotient,quotient,
      (eq_div_iff (hr _)).mpr p,(eq_div_iff (hr _)).mpr q,
      (eq_div_iff (hr _)).mpr s,(eq_div_iff (hr _)).mpr t]
  field_simp [hr]

#print axioms natural
#print axioms next

variable {Y : Type} [AddCommGroup Y] (r : E → F) (p : E →+ Y) (i : P →+ Y) (β : P → P → F)

def Law : Prop :=
  ∀ u v x y, p u = i x → p v = i y →
    r (u + v) * r (u - v) = β x y * r u ^ 2 * r v ^ 2

theorem step (h : Law r p i β) {u v : E} {x y : P}
    (hu : p u = i x) (hv : p v = i y) (k : ℕ) :
    r ((k+2) • u + v) * r (k • u + v) =
      β ((k+1) • x + y) x * r ((k+1) • u + v)^2 * r u^2 := by
  have w := h ((k+1) • u + v) u ((k+1) • x + y) x (by
    rw [map_add,map_nsmul,hu,hv,map_add,map_nsmul]) hu
  rw [show (k+1) • u + v + u = (k+2) • u + v by rw [succ_nsmul _ (k+1)];abel,
      show (k+1) • u + v - u = k • u + v by rw [succ_nsmul];abel] at w
  exact w

theorem compute (hr : ∀ z, r z ≠ 0) (hb : ∀ a b, β a b ≠ 0)
    (h : Law r p i β) {u v : E} {x y : P}
    (hu : p u = i x) (hv : p v = i y) (k : ℕ) :
    quotient r u v k = term β x y k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [quotient,term,zero_smul,zero_add]
    field_simp [hr]
  | one =>
    simp only [quotient,term,one_smul,add_comm u v]
    field_simp [hr]
  | more k a b =>
    rw [term,← b,← a]
    have z : p 0 = i 0 := by rw [map_zero,map_zero]
    exact next r hr _ _ k _ _ _ _ (hb _ _) (hb _ _) (hb _ _) (hb _ _)
      (step r p i β h hu hv k) (by simpa using step r p i β h hv z k)
      (step r p i β h hv hu k) (by simpa using step r p i β h hu z k)

#print axioms compute
end Coleman.Cube
end
