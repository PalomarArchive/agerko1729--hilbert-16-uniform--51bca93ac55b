module

public import Hilbert16.Maximum

@[expose] public section

/-!
# Weights on bounded domains (§6.16)

The correction is made *after* weighting. A bound on its unweighted
norm by itself would give no exponential gain at a collar target.
-/

noncomputable section
open Set Complex Filter Bornology
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

variable {Ω : Set ℂ} {G W : ℂ → ℂ} {C b M w : ℝ}

def multiplyExp (W G : ℂ → ℂ) (z : ℂ) : ℂ := exp (W z) * G z

theorem norm_multiplyExp (W G : ℂ → ℂ) (z : ℂ) :
    ‖multiplyExp W G z‖ = Real.exp (W z).re * ‖G z‖ := by
  rw [multiplyExp,norm_mul,norm_exp]

theorem norm_multiplyExp_le_iff (W G : ℂ → ℂ) (z : ℂ) (C : ℝ) :
    ‖multiplyExp W G z‖ ≤ C ↔ ‖G z‖ ≤ C * Real.exp (-(W z).re) := by
  rw [norm_multiplyExp,mul_comm,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]

theorem diff_multiplyExp (hW : DiffContOnCl ℂ W Ω) (hG : DiffContOnCl ℂ G Ω) :
    DiffContOnCl ℂ (multiplyExp W G) Ω :=
  ⟨hW.differentiableOn.cexp.mul hG.differentiableOn, hW.continuousOn.cexp.mul hG.continuousOn⟩

theorem bounded_weight (hb : IsBounded Ω) (hW : DiffContOnCl ℂ W Ω) (hG : DiffContOnCl ℂ G Ω)
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ C * Real.exp (-(W z).re)) {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ C * Real.exp (-(W z).re) :=
  (norm_multiplyExp_le_iff _ _ _ _).mp
    (norm_le_of_forall_mem_frontier_norm_le hb (diff_multiplyExp hW hG)
      (fun y hy => (norm_multiplyExp_le_iff _ _ _ _).mpr (h y hy)) hz)

theorem bounded_corrected (hb : IsBounded Ω) (ho : IsOpen Ω) (hw : 0 ≤ w)
    (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (hW : DiffContOnCl ℂ W Ω) (hg : ContDiffOn ℝ 1 G Ω) (hc : ContinuousOn G (closure Ω))
    (hM : 0 ≤ M) (hd : ∀ z ∈ Ω, Real.exp (W z).re * ‖dbar G z‖ ≤ M * Real.exp (-z.re))
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ C * Real.exp (-(W z).re)) {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ (C + 2 * (correctionConstant * M * Real.exp (-b) * (1+w))) *
      Real.exp (-(W z).re) := by
  have ha : AnalyticOnNhd ℝ (fun z => exp (W z)) Ω := fun z hz =>
    (hW.differentiableOn.cexp.analyticAt (ho.mem_nhds hz)).restrictScalars
  have hd' : ∀ z ∈ Ω, ‖dbar (multiplyExp W G) z‖ ≤ M * Real.exp (-z.re) := by
    intro y hy
    have h₁ := (hW.differentiableOn.cexp _ hy).differentiableAt (ho.mem_nhds hy)
    have h₂ := (hg.differentiableOn one_ne_zero _ hy).differentiableAt (ho.mem_nhds hy)
    unfold multiplyExp
    rw [dbar_mul (h₁.restrictScalars ℝ) h₂,dbar_eq_zero h₁,mul_zero,add_zero,norm_mul,norm_exp]
    exact hd y hy
  obtain ⟨F,hF,herr⟩ := correction.on_strip correctionConstant_nonneg ho hw hs
    ((ha.contDiffOn ho.uniqueDiffOn).mul hg) (hW.continuousOn.cexp.mul hc) hM hd'
  let K := correctionConstant * M * Real.exp (-b) * (1+w)
  have he (y : ℂ) : ‖multiplyExp W G y - F y‖ ≤ K := herr y
  have hf : ‖F z‖ ≤ C + K := by
    refine norm_le_of_forall_mem_frontier_norm_le hb hF ?_ hz
    intro y hy
    have hv := (norm_multiplyExp_le_iff _ _ _ _).mpr (h y hy)
    have hlow := norm_sub_norm_le (F y) (multiplyExp W G y)
    rw [norm_sub_rev] at hlow
    linarith [he y]
  apply (norm_multiplyExp_le_iff _ _ _ _).mp
  change ‖multiplyExp W G z‖ ≤ C + 2*K
  linarith [norm_sub_norm_le (multiplyExp W G z) (F z),he z]

theorem Setting.spend (S : Setting) {z : ℂ} (hz : z ∈ S.Ω) {a : ℝ}
    (h : ∀ i, z ∈ S.support i → a ≤ S.cost i z) :
    Real.exp a * ‖dbar S.G z‖ ≤ (S.q * S.M) * Real.exp (-z.re) := by
  apply (mul_le_mul_of_nonneg_left (S.defect _ hz) (Real.exp_pos _).le).trans
  rw [Finset.mul_sum]
  have hh (i : Fin S.q) : Real.exp a *
      (S.support i).indicator (fun v => Real.exp (-2 * S.cost i v)) z ≤ S.M * Real.exp (-z.re) := by
    by_cases hi : z ∈ S.support i
    · rw [indicator_of_mem hi,← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith [h _ hi])).trans (S.half_cost i z hz hi)
    · rw [indicator_of_notMem hi,mul_zero]
      exact mul_nonneg S.M_nonneg (Real.exp_pos _).le
  exact (Finset.sum_le_sum fun i _ => hh i).trans_eq (by simp [mul_assoc])

end Hilbert16.Maximum
