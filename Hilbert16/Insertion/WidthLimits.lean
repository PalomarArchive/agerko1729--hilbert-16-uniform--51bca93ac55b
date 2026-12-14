module

public import Hilbert16.Insertion.DampedJets

@[expose] public section

/-! A new width and its mixed derivatives vanish on the whole input box. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
theorem Hilbert16.Elimination.Floor.Negligible.null {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {D : Hilbert16.Elimination.Floor l} {v : ι → E} (h : D.Negligible v) : Tendsto v l (𝓝 0) := by
  apply squeeze_zero_norm' _ D.zero
  simpa only [pow_one] using h 1

namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α}

theorem System.form_grows {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ht : Tendsto (v ∘ D.box.atHit) atTop atTop) (y : Y D.f) :
    Tendsto v (D.box.free ×ˢ 𝓝 y) atTop := by
  obtain ⟨a,L,c,he⟩ := hv
  have hg : Tendsto (fun i => -D.W.charge a (D.box.atHit i)) atTop atTop := by
    refine (ht.atTop_add (((L.continuous.tendsto _).comp D.box.hy).add_const c).neg).congr'
      (Eventually.of_forall fun i => ?_)
    change v (D.box.atHit i) + -(L (D.box.y i) + c) = _
    rw [he]
    exact add_neg_cancel_right _ _
  have ha : a < 0 := by
    rcases lt_trichotomy a 0 with h|rfl|h
    · exact h
    · obtain ⟨i,hi⟩ := (hg.eventually_gt_atTop 0).exists
      simp at hi
    have hh := (D.W.charge_grows h D.box.b).comp D.box.hits
    obtain ⟨i,hi,hj⟩ := ((hg.eventually_gt_atTop 0).and (hh.eventually_gt_atTop 0)).exists
    exact ((neg_pos.mp hi).not_gt hj).elim
  have hh := D.W.charge_grows (neg_pos.mpr ha) y
  rw [D.W.charge_neg] at hh
  exact (hh.atTop_add (((L.continuous.tendsto y).comp tendsto_snd).add_const c)).congr'
    (Eventually.of_forall fun z => (he z).symm)

namespace Extension
variable {w : ℕ → ℝ} (T : Extension D w) (hw : Tendsto w atTop atTop)
include hw

theorem grows (y : Y T.E.f) : Tendsto T.logWidth (T.E.box.free ×ˢ 𝓝 y) atTop :=
  System.form_grows T.log_form ((hw.comp T.inc.tendsto_atTop).congr' (T.at_log.mono fun _ h => h.symm)) y

theorem damped (y : Y T.E.f) (k : ℕ) : Vanishes (inverseScale (T.grows hw y)) id k T.width :=
  T.E.damped (T.E.ordered tendsto_id) tendsto_snd T.log_form (T.grows hw y) k

theorem zero (y : Y T.E.f) : Tendsto T.width (T.E.box.free ×ˢ 𝓝 y) (𝓝 0) :=
  (T.damped hw y 0).small.zero

theorem small_derivative (y : Y T.E.f) : Tendsto (fderiv ℝ T.width) (T.E.box.free ×ˢ 𝓝 y) (𝓝 0) :=
  (Vanishes.small (Vanishes.derivative (k := 0) (T.damped hw y 1))).null

end Extension
end Hilbert16.Insertion
