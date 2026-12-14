module

public import Hilbert16.Interior.LinkActionFlat
public import Hilbert16.Interior.LinkAtLimit
public import Hilbert16.Interior.LinkActionSlots

@[expose] public section

/-! # A bounded corrected length above a diverging inner action -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}

def flat (y : Ordinary Q n) (a : ℝ) : Target Q n := (((y.1,y.2.1,0,y.2.2.1),a),y.2.2.2)

theorem analytic_target {x : Point Q n} (h : lower x ≠ 0) : AnalyticAt ℝ target x := by
  have hy := (nearArgs : Point Q n →L[ℝ] Ordinary Q n).analyticAt x
  have hl := (L : Point Q n →L[ℝ] ℝ).analyticAt x
  have hp := (lower : Point Q n →L[ℝ] ℝ).analyticAt x
  have he := analyticAt_snd.comp (analyticAt_snd.comp hy)
  have ht := (hl.div hp h).prod (analyticAt_fst.comp he)
  exact (((analyticAt_fst.comp hy).prod ((analyticAt_fst.comp (analyticAt_snd.comp hy)).prod ht)).prod hl).prod
    analyticAt_snd

variable {p : Q} {e b : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}
    {H : Input Q n × Plane → ℝ}

theorem Hits.compact_length (h : Hits C q p b e) (T : Bridge.Clock C (lower ∘ q ∘ C.back))
    (hl : low C q L) (hf : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H) :
    Displaced C q (endpoint H ∘ target) := by
  obtain ⟨A,ha⟩ := h.key
  obtain ⟨M,hM⟩ := hl
  have hm : ∀ᶠ i in atTop, ‖L (hits C q i)‖ ≤ M := by
    filter_upwards [h,hM] with i hi hb
    rw [Real.norm_eq_abs,abs_of_nonneg hi.2.2]
    exact hb
  obtain ⟨K⟩ := Links.key C q L Transfer.RealForm.scalar hm
  have hk := ge_of_tendsto (limit_hits C q K.limit) (h.mono fun _ h => h.2.2)
  have hi := high C q lower T
  have hv := K.limit.mul (tendsto_inv_atTop_zero.comp hi)
  rw [mul_zero] at hv
  have hz := A.limit.snd_nhds.snd_nhds
  have hg : Tendsto (target ∘ arg C q) (near C (Point Q n)) (𝓝 (flat A.value K.value)) :=
    ((A.limit.fst_nhds.prodMk_nhds (A.limit.snd_nhds.fst_nhds.prodMk_nhds
      (hv.prodMk_nhds hz.fst_nhds))).prodMk_nhds K.limit).prodMk_nhds hz.snd_nhds
  have he := analytic_endpoint (hf _ ha _ hk)
  have hr := K.packet.scalar.mul (reciprocal lower T)
  have hy := A.full (A.ratio hr) K.packet.scalar
  refine (hy.at_limit hg he).done ?_
  filter_upwards [hg.eventually he.eventually_analyticAt,hi.eventually_gt_atTop 0] with x hx hi
  exact hx.comp_of_eq (analytic_target hi.ne') rfl

end Hilbert16.Interior.Links.Action
