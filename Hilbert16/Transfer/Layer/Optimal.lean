module

public import Hilbert16.Transfer.Layer.Truncate

@[expose] public section

/-! Exponentially accurate regular transfer on the full
logarithmic cone of complex rates. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {X : Type*} {l : Filter X} {Q : X → ℂ}

lemma small (h : One.Domain l Q) : ∀ᶠ x in l, ‖Complex.exp (-Q x)‖ ≤ 1/2 ∧ ‖Q x*Complex.exp (-Q x)‖ ≤ 1/2 := by
  filter_upwards [h.cone.eventually_ge_atTop 2] with x hx
  have hp := norm_nonneg (Q x)
  have ht : 1 < 2+‖Q x‖ := by linarith
  have he : (2+‖Q x‖)^2 ≤ Real.exp (Q x).re := by
    rw [le_div_iff₀ (Real.log_pos ht)] at hx
    rw [← Real.exp_log (by positivity : 0 < 2+‖Q x‖),← Real.exp_nat_mul,Real.exp_le_exp]
    exact hx
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,← div_eq_mul_inv]
  constructor
  · rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith

namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {a : ℝ} {q : ℂ}

def B := 32*D.L.radius/D.L.width
lemma bpos : 0 < D.B := div_pos (mul_pos (by norm_num) D.L.rpos) D.L.wpos

lemma error_bound (ha : 0 < a) (hq : 64/a ≤ q.re) :
    D.error q ⌊a*‖q‖⌋₊ ≤ D.B*Real.exp (-(a/4)*‖q‖) := by
  have hr : 0 < q.re := (by positivity : 0 < 64/a).trans_le hq
  have ht : 16*‖q‖/q.re ≤ a/4*‖q‖ := by
    rw [div_le_iff₀ ha] at hq
    rw [div_le_iff₀ hr]
    nlinarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg q)]
  have he := Slow.half_optimal a ‖q‖
  have hp := D.bpos
  calc
    _ = D.B*((1/2:ℝ)^(⌊a*‖q‖⌋₊+1)*Real.exp (16*‖q‖/q.re)) := by unfold error B; rw [pow_succ]; ring
    _ ≤ D.B*(Real.exp (-a/2*‖q‖)*Real.exp (a/4*‖q‖)) := by gcongr
    _ = _ := by rw [← Real.exp_add,show -a/2*‖q‖+a/4*‖q‖ = -(a/4)*‖q‖ by ring]

variable [CompleteSpace Y] {u : X → Y} (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J)
include h hu

theorem optimal (ha : 0 < a) (ha' : a ≤ 1/(4*D.C)) :
    ∀ᶠ x in l, D.Endpoint (Q x) (u x) ∧
      ‖D.endpt (Q x,u x) - D.read ⌊a*‖Q x‖⌋₊ (((u x,Q x*Complex.exp (-Q x)),Complex.exp (-Q x)),(Q x)⁻¹)‖ ≤
      D.B*Real.exp (-(a/4)*‖Q x‖) := by
  have hc : 0 < a/4 := by positivity
  have ht : Tendsto (fun x => D.B*Real.exp (-(a/4)*‖Q x‖)) l (𝓝 0) := by
    simpa only [Function.comp_apply,neg_mul,mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.large.const_mul_atTop hc))).const_mul D.B
  filter_upwards [h.real.eventually_ge_atTop (64/a),h.large.eventually_ge_atTop (4*D.C),hu,small h,
    ht.eventually_lt_const (by linarith [D.L.rpos] : 0 < D.L.radius/4)] with x hx hi hy hz hr
  have he := D.error_bound ha hx
  have hs : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]; exact Slow.scale_optimal D.pos ha ha' hi
  have hv := D.estimate ((by positivity : 0 < 64/a).trans_le hx) hy (hz.2.trans (by norm_num)) hs (he.trans_lt hr)
  exact ⟨hv.1,hv.2.trans he⟩

theorem eventually_endpoint : ∀ᶠ x in l, D.Endpoint (Q x) (u x) := by
  have hp := D.pos
  exact (D.optimal h hu (by positivity : 0 < 1/(4*D.C)) le_rfl).mono fun _ h => h.1

theorem approximates :
    One.Approximates l 1 Q (fun v i k x => Columns.columns D.family v i k (u x)) (fun x => D.endpt (Q x,u x)) := by
  intro K
  have hp := D.pos
  have hr := D.L.rpos
  have hm := D.bpos
  refine ⟨K+1,?_⟩
  filter_upwards [(eventually_lt_nhds (by positivity : 0 < 1/(4*D.C))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha'
  let C := max (D.B+2*D.L.radius) (4*D.L.radius*((K:ℝ)+2))
  refine ⟨C,a/4,by positivity,?_⟩
  filter_upwards [D.optimal h hu ha' ha.le,h.large.eventually_ge_atTop (4*D.C),hu,small h] with x hx hi hy hz
  simp only [Pi.sub_apply,mul_one,Columns.frozen]
  have hw : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]
    exact Slow.scale_optimal hp ha' ha.le hi
  have hv := Columns.approximate D.family hy hz.1 hz.2 hw K
  rw [Complex.norm_exp,Complex.neg_re,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show ((K:ℝ)+1)*(-(Q x).re) = -((K:ℝ)+1)*(Q x).re by ring] at hv
  have hk := (Slow.half_optimal a ‖Q x‖).trans (Real.exp_le_exp.mpr
    (show -a/2*‖Q x‖ ≤ -(a/4)*‖Q x‖ by nlinarith [norm_nonneg (Q x)]))
  have h₁ : D.B+2*D.L.radius ≤ C := le_max_left _ _
  have h₂ : 4*D.L.radius*((K:ℝ)+2) ≤ C := le_max_right _ _
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx.2 hv)).trans ?_
  simp only [show D.family.M = D.L.radius from rfl]
  linarith only [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(a/4)*‖Q x‖)).le,
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (1+‖Q x‖)^(K+1)*Real.exp (-((K:ℝ)+1)*(Q x).re)),
    mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*D.L.radius)]

end Data
end Hilbert16.Transfer.Layer

