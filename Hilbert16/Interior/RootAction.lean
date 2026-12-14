module

public import Hilbert16.Interior.Straightening

@[expose] public section

/-!
# Action and detuning at a simple root (equations 13.25–27)

k is the positive absolute value of the action prefactor,
and σ its sign. The ratio identity gives an arbitrarily
small detuning near the origin of profile space.
-/

namespace Hilbert16.Interior

open Set Filter Function Diagonal
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space P n → ℝ} {p : P}

namespace Diagonal.Correction

variable (C : Correction r l b p) (x : Space P n)

def action (k t : ℝ) := k*Real.exp ((l:ℝ)*C.time x t)
def gamma (σ B t : ℝ) := σ*C.invariant B x t / (l:ℝ)

def denominator (u : Space P n) := (l:ℝ)*C.H (zeroProfiles u)*Real.exp ((l:ℝ)*C.g u)
def ratio (u : Space P n) := C.R u/C.denominator u

theorem action_positive {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < C.action x k t :=
  mul_pos hk (Real.exp_pos _)

theorem action_deriv {t : ℝ} (h : C.At (monomials r x t)) (k : ℝ) :
    HasDerivAt (C.action x k) ((l:ℝ)*C.action x k t*C.rate (monomials r x t)) t :=
  ((((C.time_deriv h).const_mul (l:ℝ)).exp).const_mul k).congr_deriv (by unfold action; ring)

theorem gamma_constant {s t : ℝ} (hst : s < t) (h : ∀ u ∈ Icc s t, C.At (monomials r x u))
    (σ B : ℝ) : ∀ u ∈ Icc s t, C.gamma x σ B u = C.gamma x σ B s := by
  intro u hu
  unfold gamma
  rw [C.constant hst h B u hu]

theorem base_eq {B σ k : ℝ} (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    B*Real.exp ((l:ℝ)*t)*C.denominator (monomials r x t) = (l:ℝ)*σ*C.action x k t := by
  simp only [denominator,show zeroProfiles (monomials r x t) = zeroProfiles x from rfl,action,time,
    mul_add,Real.exp_add]
  linear_combination -(l:ℝ)*Real.exp ((l:ℝ)*t)*Real.exp ((l:ℝ)*C.g (monomials r x t))*hc

theorem invariant_eq {B σ : ℝ} (hl : l ≠ 0) (hs : σ^2=1) (t : ℝ) :
    C.invariant B x t = (l:ℝ)*σ*C.gamma x σ B t := by
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  unfold gamma
  field_simp
  rw [hs]
  simp

theorem unit_eq {B σ k : ℝ} (hl : l ≠ 0) (hs : σ^2 = 1) (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    B*Real.exp ((l:ℝ)*t)*C.unit (monomials r x t) =
      (l:ℝ)*σ*(C.action x k t + C.gamma x σ B t) := by
  change B*Real.exp ((l:ℝ)*t)*(C.denominator _ + C.R _) = _
  rw [mul_add,C.base_eq x hc]
  change _ + C.invariant B x t = _
  rw [C.invariant_eq x hl hs,mul_add]

theorem ratio_eq {B σ k : ℝ} (hl : l ≠ 0) (hs : σ^2=1) (hk : 0 < k)
    (hc : σ*k = B*C.H (zeroProfiles x)) (t : ℝ) :
    C.gamma x σ B t / C.action x k t = C.ratio (monomials r x t) := by
  have he : (l:ℝ)*σ ≠ 0 := by
    apply mul_ne_zero (by exact_mod_cast hl)
    intro h
    simp [h] at hs
  have hb := C.base_eq x hc t
  have hne : B*Real.exp ((l:ℝ)*t) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hb
    exact (mul_ne_zero he (C.action_positive x hk t).ne') hb.symm
  rw [← mul_div_mul_left _ _ he,← C.invariant_eq x hl hs,← hb,invariant,mul_div_mul_left _ _ hne]
  rfl

theorem small_ratio (hl : l ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (p,0), |C.ratio w| < ε := by
  have hz := (C.shifted hl).self_of_nhds.2
  have hn := C.near.self_of_nhds.nonzero
  change C.denominator (p,0) + C.R (p,0) ≠ 0 at hn
  rw [hz,add_zero] at hn
  have ha : AnalyticAt ℝ C.denominator (p,0) :=
    (analyticAt_const.mul (C.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
      (analyticAt_const.mul C.analytic_g).rexp'
  have hr : AnalyticAt ℝ C.ratio (p,0) := C.analytic_R.div ha hn
  exact hr.continuousAt.abs (Iio_mem_nhds (by simpa [ratio,hz] using hε))

end Diagonal.Correction

namespace Root.Normal

variable {f : Space P n × ℝ → ℝ} {z₀ : ℝ} (A : Normal r l f p z₀)

/-- The root equation in action time, multiplied by the derivative
of action with respect to logarithmic time. -/
theorem action_motion {x : Space P n} {y : ℝ → ℝ} {B σ k t : ℝ} (hl : l ≠ 0)
    (hs : σ^2 = 1) (hk : 0 < k) (hc : σ*k = B*A.clock.H (zeroProfiles x))
    (h : A.At (monomials r x t,y t))
    (hd : HasDerivAt y (B*Real.exp ((l:ℝ)*t)*f (monomials r x t,y t)) t) :
    let w := A.clock.action x k t
    let γ := A.clock.gamma x σ B t
    let g := A.coupled (monomials r x (A.clock.time x t),A.state x y t)/(l:ℝ)
    HasDerivAt (A.state x y)
      (deriv (A.clock.action x k) t * (σ*(1+γ/w)*A.state x y t + g/w)) t := by
  have hn : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  have hw := (A.clock.action_positive x hk t).ne'
  dsimp only
  refine (A.motion h hd).congr_deriv ?_
  rw [A.clock.unit_eq x hl hs hc, (A.clock.action_deriv x h.regular k).deriv]
  field_simp

end Root.Normal
end
end Hilbert16.Interior
