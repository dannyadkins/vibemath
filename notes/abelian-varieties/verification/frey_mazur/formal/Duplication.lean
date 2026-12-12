import frey_mazur.formal.Dyadic

set_option autoImplicit false
noncomputable section
namespace Coleman.Duplication
open Filter Topology _root_.Coleman.Dyadic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → E → ℂ}

def logs (b : E → E → ℂ) (p : E × E) := Complex.log (b p.1 p.2)

structure System (b : E → E → ℂ) where
  nz : ∀ x y, b x y ≠ 0
  compatibility : ∀ x y, b (x+x) (y+y) * b x x ^ 2 * b y y ^ 2 =
    b (x+y) (x+y) * b (x-y) (x-y) * b x y ^ 4
  small : Cubic (logs b)

def step (b : E → E → ℂ) (k : ℕ) (x : E) := b (s (k+1) x) (s (k+1) x) ^ ((4 : ℕ)^k)

def finite (b : E → E → ℂ) (n : ℕ) (x : E) := ∏ k ∈ Finset.range n, step b k x

def tail (b : E → E → ℂ) (k : ℕ) (x y : E) := b (s k x) (s k y) ^ ((4 : ℕ)^k)

def lift (b : E → E → ℂ) (x : E) :=
  Complex.exp (∑' k, t (logs b) k (s 1 x,s 1 x))

theorem nonzero (x : E) : lift b x ≠ 0 := Complex.exp_ne_zero _

variable (D : System b)
include D

theorem increment (k : ℕ) (x y : E) :
    step b k (x+y) * step b k (x-y) * tail b (k+1) x y =
      tail b k x y * step b k x ^ 2 * step b k y ^ 2 := by
  have h := congrArg (fun z : ℂ => z ^ ((4 : ℕ)^k))
    (D.compatibility (s (k+1) x) (s (k+1) y)).symm
  have e (z : ℂ) (m : ℕ) : (z^m)^((4 : ℕ)^k) = (z^((4 : ℕ)^k))^m := by
    rw [← pow_mul,Nat.mul_comm, pow_mul]
  simp only [twice,mul_pow,e] at h
  have m : s (k+1) (x+y) = s (k+1) x + s (k+1) y := smul_add _ _ _
  have n : s (k+1) (x-y) = s (k+1) x - s (k+1) y := smul_sub _ _ _
  unfold step tail
  rw [m,n,pow_succ (4 : ℕ),pow_mul]
  exact h

theorem identity (n : ℕ) (x y : E) :
    finite b n (x+y) * finite b n (x-y) * tail b n x y =
      b x y * finite b n x ^ 2 * finite b n y ^ 2 := by
  induction n with
  | zero => simp [finite,tail,s]
  | succ n ih =>
    have f (z : E) : finite b (n+1) z = finite b n z * step b n z := Finset.prod_range_succ _ _
    simp only [f]
    rw [mul_mul_mul_comm (finite _ _ (x+y)),mul_assoc,increment D,
      ← mul_assoc,← mul_assoc,ih]
    ring

theorem exp (k : ℕ) (x y : E) : Complex.exp (t (logs b) k (x,y)) = tail b k x y := by
  change Complex.exp (4 ^ k * Complex.log (b (s k x) (s k y))) = _
  rw [show (4 : ℂ)^k = (((4 : ℕ)^k : ℕ) : ℂ) by push_cast; rfl,
    Complex.exp_nat_mul,Complex.exp_log (D.nz _ _)]
  rfl

theorem limit (x : E) : Tendsto (fun n => finite b n x) atTop (𝓝 (lift b x)) := by
  have h := (D.small.summable (s 1 x,s 1 x)).hasSum.tendsto_sum_nat
  apply (h.cexp).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [Complex.exp_sum,finite]
  apply Finset.prod_congr rfl
  intro k _
  rw [exp D]
  unfold tail step
  rw [advance]

theorem remainder (x y : E) : Tendsto (fun n => tail b n x y) atTop (𝓝 1) := by
  simpa only [Complex.exp_zero,exp D] using
    (D.small.summable (x,y)).tendsto_atTop_zero.cexp

theorem law (x y : E) :
    lift b (x+y) * lift b (x-y) = b x y * lift b x ^ 2 * lift b y ^ 2 := by
  have h := ((limit D (x+y)).mul (limit D (x-y))).mul (remainder D x y)
  rw [mul_one] at h
  apply tendsto_nhds_unique h
  exact ((tendsto_const_nhds.mul ((limit D x).pow 2)).mul ((limit D y).pow 2)).congr'
    (Eventually.of_forall fun n => (identity D n x y).symm)

#print axioms increment
#print axioms limit
#print axioms law

theorem zero (e : b 0 0 = 1) : lift b 0 = 1 := by
  have h : ∀ n, finite b n 0 = 1 := by simp [finite,step,s,e]
  exact tendsto_nhds_unique (limit D 0) (by simp only [h];exact tendsto_const_nhds)

set_option maxHeartbeats 600000 in
theorem near : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ (lift b) x := by
  filter_upwards [_root_.Metric.ball_mem_nhds (0 : E) (half_pos D.small.pos)] with x hx
  have n : ‖s 1 x‖ < D.small.R / 2 :=
    (contract 1 x).trans_lt (by rwa [_root_.Metric.mem_ball,dist_zero_right] at hx)
  have h := D.small.series (s 1 x,s 1 x) (by rw [Prod.norm_def,max_self];exact n)
  let f : E → E × E := fun z => (s 1 z,s 1 z)
  have d : DifferentiableAt ℂ f x := (diff 1 x).prodMk (diff 1 x)
  exact (h.comp (f := f) x d).cexp

#print axioms zero
#print axioms near
end Coleman.Duplication
end
