module

public import Hilbert16.Transfer.Slow.Data

@[expose] public section

/-! The holomorphic stable endpoint and its two-variable approximation.
The same endpoint agrees with every classical solution in the disc. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}

variable [CompleteSpace Y] {q : ℂ} {u : ℂ × Y}

def arc : ℂ × Y → Arc := D.stable.solution.choose
def endpt (u : ℂ × Y) := D.arc u right

lemma arc_spec (h : u ∈ D.domain) : ‖D.arc u‖ < D.L.radius ∧
    ODE.step D.velocity Prod.fst D.input (u,D.arc u) = D.arc u :=
  D.stable.solution.choose_spec.2 u h

theorem endpt_hol (h : u ∈ D.domain) : AnalyticAt ℂ D.endpt u :=
  ((ContinuousMap.evalCLM ℂ right : Arc →L[ℂ] ℂ).analyticAt _).comp (D.stable.solution.choose_spec.1 u h)

theorem endpt_bound (h : u ∈ D.domain) : ‖D.endpt u‖ < D.L.radius :=
  ((D.arc u).norm_coe_le_norm _).trans_lt (D.arc_spec h).1

theorem endpt_eq {f : ℝ → ℂ} (h : u ∈ D.domain) (h₀ : f 0 = D.input u)
    (hb : ∀ t : Time, ‖f t‖ ≤ D.L.radius)
    (hd : ∀ t : Time, HasDerivAt f (-u.1*f t+D.velocity (u,clock t,f t)) (t:ℝ)) :
    D.endpt u = f 1 := by
  obtain ⟨hv,he⟩ := D.arc_spec h
  have ht := D.stable.compare (r := 0) h hv.le he h₀ hb (by simpa using hd) right
  simpa [endpt,right,sub_eq_zero] using ht

theorem endpt_actual (h : u ∈ D.domain) :
    ∃ f : ℝ → ℂ, f 0 = D.input u ∧ f 1 = D.endpt u ∧ ∀ t : Time,
      ‖f t‖ < D.L.radius ∧ HasDerivAt f (-u.1*f t+D.velocity (u,clock t,f t)) (t:ℝ) := by
  obtain ⟨hv,he⟩ := D.arc_spec h
  obtain ⟨f,hf,hd⟩ := D.stable.actual h hv.le he
  exact ⟨f,hf,(hd right).1,fun t => ⟨by rw [(hd t).1]; exact ((D.arc u).norm_coe_le_norm t).trans_lt hv,(hd t).2⟩⟩

theorem estimate (hu : (q,y) ∈ D.domain) {j : ℕ} (hs : D.family.scale j*‖q⁻¹‖ ≤ 1/2) (K : ℕ) :
    ‖D.endpt (q,y)-D.family.sum j K y (Complex.exp (-q)) q⁻¹‖ ≤
      8*D.L.radius*‖q‖*(1/2:ℝ)^(j+1) + 4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re) := by
  have hq := D.re_pos hu
  have h₁ : 1 ≤ q.re := D.one_le.trans hu.1.le
  have hnorm : 1 ≤ ‖q‖ := h₁.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hw : ‖Complex.exp (-q)‖ ≤ 1/2 := by
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp q.re])
  have hh : D.L.scale j (y,q⁻¹) ≤ 1/2 := (D.scale j).trans hs
  have hi : q*D.L.step (y,q⁻¹) = 1 := by rw [D.step]; exact mul_inv_cancel₀ (D.ne_zero hu)
  obtain ⟨hv,he⟩ := D.arc_spec hu
  have ht := Law.endpoint (D.arg_good hu) hq hi (hh.trans (by norm_num)) D.stable hu hv.le he (fun _ _ => rfl) rfl rfl
  have hz := D.family.approximate hu.2 hw hs K
  rw [Complex.norm_exp,Complex.neg_re,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
    show ((K:ℝ)+1)*(-q.re) = -((K:ℝ)+1)*q.re by ring] at hz
  have hr := D.rpos
  have hsm := D.L.spos
  have hp := D.L.cost_pos
  have hs' := D.family.scale_pos j
  have hb : 0 ≤ D.L.scale j (y,q⁻¹) := by unfold Law.scale; positivity
  have h' : 6*D.L.small*‖q‖/q.re ≤ 6*D.L.radius*‖q‖ :=
    (div_le_self (by positivity) h₁).trans (by gcongr; exact D.L.small_le)
  have h'' : 2*D.L.radius ≤ 2*D.L.radius*‖q‖ := le_mul_of_one_le_right (by positivity) hnorm
  calc
    _ ≤ ‖D.endpt (q,y)-D.read j ((y,Complex.exp (-q)),q⁻¹)‖ +
      ‖D.read j ((y,Complex.exp (-q)),q⁻¹)-D.family.sum j K y (Complex.exp (-q)) q⁻¹‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 6*D.L.small*‖q‖/q.re*D.L.scale j (y,q⁻¹)^(j+1) +
      (2*D.L.radius*(D.family.scale j*‖q⁻¹‖)^(j+1)+4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re)) := add_le_add ht hz
    _ ≤ 6*D.L.radius*‖q‖*(1/2:ℝ)^(j+1) +
      (2*D.L.radius*‖q‖*(1/2:ℝ)^(j+1)+4*D.L.radius*Real.exp (-((K:ℝ)+1)*q.re)) := by gcongr
    _ = _ := by ring

end Data
end Hilbert16.Transfer.Slow

