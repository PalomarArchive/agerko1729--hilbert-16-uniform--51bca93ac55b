module

public import Hilbert16.Flags.MaskTest

@[expose] public section

/-! The upper end of the intermediate range recovers
exponential decay at an actual cutoff. If the range has no
upper end, the tested error vanishes identically. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}


namespace Masks
variable (M : Masks l) {r b : ℝ} {v : ι → ℝ}

def Damped (i : ι) (r v : ℝ) := v = 0 ∨ ∃ d ∈ M.weights i, v ≤ Real.exp (-r*d)

theorem rate (hr : 0 ≤ r) (hv : ∀ᶠ i in l,0 ≤ v i) (he : ∀ᶠ i in l,M.Damped i r (v i)) :
    Rate M.test M.U r (v ∘ Prod.fst) := by
  intro a ha
  have hw : ∀ᶠ p in M.test,p ∈ M.within := M.test_iff.mpr ⟨0,.of_forall fun _ _ _ h => h⟩
  filter_upwards [hw,M.fst.eventually hv,M.fst.eventually he,M.rises.eventually_ge_atTop 0] with p hw hv he hu
  rw [comp_apply,Real.norm_of_nonneg hv]
  rcases he with h | ⟨d,hd,he⟩
  · rw [h]; exact (Real.exp_pos _).le
  apply he.trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonpos_left (hw _ hd) (neg_nonpos.mpr hr)).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg ha.le) hu)

theorem damped (h : Rate M.test M.U r (v ∘ Prod.fst)) (hb : 0 < b) (hr : b < r) :
    ∀ᶠ i in l,M.Damped i b (v i) := by
  obtain ⟨A,ha⟩ := M.test_iff.1 (h b hr)
  filter_upwards [ha,M.cheap A,M.large.eventually_gt_atTop 0] with i hi hw hv
  by_cases he : (M.weights i).Nonempty
  · let d := (M.weights i).min' he
    have hd : d ∈ M.weights i := Finset.min'_mem _ _
    refine .inr ⟨d,hd,?_⟩
    have hz : M.U (i,d/M.V i) = d := div_mul_cancel₀ _ hv.ne'
    have hq := hi (d/M.V i) ((le_div_iff₀ hv).mpr (hw _ hd)) (fun t ht => hz.le.trans (Finset.min'_le _ _ ht))
    rw [hz] at hq
    exact (le_abs_self _).trans hq
  left
  have tz : Tendsto (fun t : ℝ => Real.exp (-b*(t*M.V i))) atTop (𝓝 0) := by
    have hl := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hv))
    simpa only [comp_def,id_eq,mul_assoc,mul_comm (M.V i)] using hl
  refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto tz ?_) (norm_nonneg _))
  exact (eventually_ge_atTop A).mono fun t ht => hi t ht fun d hd => (he ⟨d,hd⟩).elim

end Masks


end Hilbert16.Flags.Response
