module

public import Hilbert16.Maximum.Hyperbolic

@[expose] public section

/-!
# Agreement of lateral limits (§6.24)

Translate and scale the holomorphic logarithmic coordinate so that
its real part at the target is zero and its angles have a strict
margin. Injectivity of the coordinate is unnecessary. The size of
the window can be chosen after the desired accuracy.
-/

noncomputable section
open Set Filter Complex Bornology Topology
namespace Hilbert16.Maximum

/-- The bounds refer to the frontier in the original domain. -/
structure Window (F : ℂ → ℂ) (z : ℂ) (R a : ℝ) where
  Ω : Set ℂ
  hb : IsBounded Ω
  center : z ∈ closure Ω
  ψ : ℂ → ℂ
  hol : DiffContOnCl ℂ ψ Ω
  analytic : DiffContOnCl ℂ F Ω
  axis : (ψ z).re = 0
  angle : ∀ y ∈ frontier Ω, |(ψ y).im| ≤ a

variable {F : ℂ → ℂ} {z : ℂ} {R a B p t d k σ m : ℝ}

theorem Window.interior (D : Window F z R a)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < Real.pi/2) (hR : t ≤ Real.cosh R * Real.cos a)
    (h : ∀ u ∈ frontier D.Ω, ‖F u‖ ≤ Real.exp B ∨
      (|(D.ψ u).re| = R ∧ ‖F u‖ ≤ Real.exp (B+t))) : ‖F z‖ ≤ Real.exp (B+1) := by
  have hh := window D.hb D.analytic D.hol ht ha ha' D.angle h D.center
  rw [D.axis, Real.cosh_zero, mul_one] at hh
  have hpos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  exact hh.trans (Real.exp_le_exp.mpr (add_le_add_right
    ((div_le_one (mul_pos (Real.cosh_pos R) hpos)).mpr hR) B))

theorem exists_window (ha : 0 ≤ a) (ha' : a < Real.pi/2) (t : ℝ) :
    ∃ R : ℝ, 0 < R ∧ t ≤ Real.cosh R * Real.cos a := by
  have hp := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2*(t/Real.cos a))))).exists
  refine ⟨R,hR,(div_le_iff₀ hp).mp ?_⟩
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-R)]

/-- A vertical tilt gains on the opposite side and leaves the
modulus at the real target unchanged. -/
def tilt (ψ : ℂ → ℂ) (b : ℝ) (z : ℂ) : ℂ := (-I * b) * ψ z

@[simp] theorem tilt_re (ψ : ℂ → ℂ) (b : ℝ) (z : ℂ) :
    (tilt ψ b z).re = b * (ψ z).im := by simp [tilt,mul_re,mul_im]

theorem Window.one_side (D : Window F z R a) (ha : 0 ≤ a) (ha' : a < Real.pi/2)
    (hσ : |σ| ≤ 1) (hm : 0 ≤ m) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hgain : B+p+1 ≤ m*d) (hk : p+1+m*a ≤ k) (hR : B+p+1+m*a ≤ Real.cosh R * Real.cos a)
    (hz : (D.ψ z).im = 0)
    (hb : ∀ y ∈ frontier D.Ω, ‖F y‖ ≤ Real.exp B)
    (hbd : ∀ y ∈ frontier D.Ω, |(D.ψ y).re| = R ∨ σ * (D.ψ y).im ≤ -d ∨
      ‖F y‖ ≤ Real.exp (-k)) :
    ‖F z‖ ≤ Real.exp (-p) := by
  let W := tilt D.ψ (m*σ)
  have hW : DiffContOnCl ℂ W D.Ω :=
    ⟨D.hol.differentiableOn.const_mul _,continuousOn_const.mul D.hol.continuousOn⟩
  let E : Window (multiplyExp W F) z R a :=
    ⟨D.Ω,D.hb,D.center,D.ψ,D.hol,diff_multiplyExp hW D.analytic,D.axis,D.angle⟩
  have hh : ‖multiplyExp W F z‖ ≤ Real.exp ((-p-1)+1) := by
    refine E.interior (by positivity) ha ha' hR ?_
    intro y hy
    have ht : σ * (D.ψ y).im ≤ a := calc
      _ ≤ |σ * (D.ψ y).im| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (D.angle _ hy)
    have hl := mul_le_mul_of_nonneg_left ht hm
    have he {r s : ℝ} (hu : ‖F y‖ ≤ Real.exp r)
        (hu' : m * (σ * (D.ψ y).im) + r ≤ s) : ‖multiplyExp W F y‖ ≤ Real.exp s := by
      rw [norm_multiplyExp,show W = tilt D.ψ (m*σ) from rfl,tilt_re,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
      rwa [← Real.exp_add,Real.exp_le_exp]
    rcases hbd _ hy with hend | hop | hside
    · exact Or.inr ⟨hend,he (hb _ hy) (by linarith)⟩
    · exact Or.inl (he (hb _ hy) (by linarith [mul_le_mul_of_nonneg_left hop hm]))
    · exact Or.inl (he hside (by linarith))
  simpa [norm_multiplyExp,W,hz] using hh

/-- Indices can include the test, anchor and target, to express
uniformity with a single filter. -/
theorem norm_tendsto_of_orders {X : Type*} {l : Filter X} {f : X → ℂ}
    (h : ∀ p : ℝ, 0 ≤ p → ∀ᶠ x in l, ‖f x‖ ≤ Real.exp (-p)) :
    Tendsto f l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (|Real.log ε|+1) (by positivity)] with x hx
  rw [dist_zero_right]
  apply hx.trans_lt
  rw [← Real.exp_log hε,Real.exp_lt_exp,Real.log_exp]
  linarith [neg_abs_le (Real.log ε)]

variable {X : Type*} {l : Filter X} {f : X → ℂ → ℂ} {u : X → ℂ}

def Lateral (l : Filter X) (f : X → ℂ → ℂ) (u : X → ℂ) (σ d a B : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℝ, ∀ᶠ x in l, ∃ D : Window (f x) (u x) R a,
    (D.ψ (u x)).im = 0 ∧ (∀ y ∈ frontier D.Ω, ‖f x y‖ ≤ Real.exp B) ∧
      ∀ y ∈ frontier D.Ω, |(D.ψ y).re| = R ∨ σ * (D.ψ y).im ≤ -d ∨ ‖f x y‖ ≤ Real.exp (-k)

theorem Lateral.tendsto (h : Lateral l f u σ d a B) (hσ : |σ| ≤ 1) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a < Real.pi/2) (hB : 0 ≤ B) :
    Tendsto (fun x => f x (u x)) l (𝓝 0) := by
  refine norm_tendsto_of_orders fun p hp => ?_
  let m := (B+p+1)/d
  have hm : 0 ≤ m := by positivity
  obtain ⟨R,hR,hR'⟩ := exists_window ha ha' (B+p+1+m*a)
  filter_upwards [h R hR (p+1+m*a)] with x hx
  obtain ⟨D,hz,hb,hfront⟩ := hx
  exact D.one_side ha ha' hσ hm hB hp (div_mul_cancel₀ _ hd.ne').ge le_rfl hR' hz hb hfront

/-- The two boundary values at an ordinary input must agree. -/
theorem lateral_eq [l.NeBot] {c₁ c₂ : ℂ}
    (h₁ : Lateral l (fun x z => f x z - c₁) u 1 d a B)
    (h₂ : Lateral l (fun x z => f x z - c₂) u (-1) d a B)
    (hd : 0 < d) (ha : 0 ≤ a) (ha' : a < Real.pi/2) (hB : 0 ≤ B) : c₁ = c₂ := by
  have h₃ : Tendsto (fun x => f x (u x)) l (𝓝 c₁) := by
    simpa using (h₁.tendsto (by simp) hd ha ha' hB).add_const c₁
  have h₄ : Tendsto (fun x => f x (u x)) l (𝓝 c₂) := by
    simpa using (h₂.tendsto (by simp) hd ha ha' hB).add_const c₂
  exact tendsto_nhds_unique h₃ h₄

/-- After identifying the two limits one may approach either side
arbitrarily closely. No bound on the angle at the center is needed. -/
theorem window_converges (ha : 0 ≤ a) (ha' : a < Real.pi/2) (hB : 0 ≤ B)
    (h : ∀ R : ℝ, 0 < R → ∀ k : ℝ, ∀ᶠ x in l, ∃ D : Window (f x) (u x) R a,
      ∀ y ∈ frontier D.Ω, ‖f x y‖ ≤ Real.exp (-k) ∨
        (|(D.ψ y).re| = R ∧ ‖f x y‖ ≤ Real.exp B)) :
    Tendsto (fun x => f x (u x)) l (𝓝 0) := by
  refine norm_tendsto_of_orders fun p hp => ?_
  obtain ⟨R,hR,hR'⟩ := exists_window ha ha' (B+(p+1))
  filter_upwards [h R hR (p+1)] with x hx
  obtain ⟨D,hfront⟩ := hx
  rw [show -p = -(p+1)+1 by ring]
  apply D.interior (by positivity) ha ha' hR'
  rwa [show -(p+1)+(B+(p+1)) = B by ring]

end Hilbert16.Maximum
