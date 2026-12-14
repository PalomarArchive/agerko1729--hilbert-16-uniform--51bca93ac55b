module

public import Hilbert16.Flags.LayerJets
public import Hilbert16.Flags.DiscJets

@[expose] public section

/-! Damping at a compensated cutoff controls every
fixed power of the imaginary coordinate. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {z : Point n Y} {t : ℂ} {r C u : ℝ}

theorem JetDamped.exponential (h : L.JetDamped i z r u) (hc : L.Compensation i z r (jetPrice i z t C)) :
    u ≤ Real.exp (-C*(expense i z+costHeight i t)) := by
  cases h with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hj ho hl hs hb =>
    have hd := (hc.dominates j s hj ho hl hs).2
    rw [jetPrice_mul hc.nonneg] at hd
    apply hb.trans
    rw [Real.exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg hd

theorem JetDamped.height (h : L.JetDamped i z r u) (ht : t.im ≠ 0) (hi : i ≠ Fin.last n)
    (k : ℕ) (hc : L.Compensation i z r (jetPrice i z t k)) : u ≤ |t.im|^k := by
  have ha : 0 < |t.im| := abs_pos.mpr ht
  have he : -Real.log |t.im| ≤ costHeight i t := by
    rw [costHeight,ite_eq_right hi,← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr ha) (le_add_of_nonneg_left zero_le_one)
  apply (h.exponential hc).trans
  conv_rhs => rw [← Real.exp_log ha,← Real.exp_nat_mul]
  rw [Real.exp_le_exp,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by unfold expense; linarith [hc.nonneg]) (Nat.cast_nonneg _)

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {z : ℂ} {F G : ℂ → ℂ} {N k : ℕ} {M : ℝ}

lemma difference (hf : ContDiffAt ℝ (N+1:ℕ) F z) (hg : ContDiffAt ℝ (N+1:ℕ) G z)
    (h : ‖F z-G z‖ ≤ M)
    (hd : ∀ k ≤ N,‖iteratedFDeriv ℝ k (dbar F) z‖ + ‖iteratedFDeriv ℝ k (dbar G) z‖ ≤ M) :
    DiscData N (F-G) z M := by
  refine ⟨hf.sub hg,h,fun j hj => ?_⟩
  have he : dbar (F-G) =ᶠ[𝓝 z] dbar F - dbar G := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with w hu hv
    simp only [dbar,Pi.sub_apply,fderiv_sub (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)),sub_apply]
    ring
  have hu := dbar_contDiffAt (n:=N) (by simpa only [Nat.cast_add,Nat.cast_one] using hf)
  have hv := dbar_contDiffAt (n:=N) (by simpa only [Nat.cast_add,Nat.cast_one] using hg)
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_sub_apply (hu.of_le (by exact_mod_cast hj)) (hv.of_le (by exact_mod_cast hj))]
  exact (norm_sub_le _ _).trans (hd j hj)

lemma no_defect (h : AnalyticAt ℂ F z) (k : ℕ) : iteratedFDeriv ℝ k (dbar F) z = 0 := by
  have he : dbar F =ᶠ[𝓝 z] 0 := h.eventually_analyticAt.mono fun _ h => dbar_eq_zero h.differentiableAt
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero]
  rfl

end Hilbert16.Flags.DiscEstimate

