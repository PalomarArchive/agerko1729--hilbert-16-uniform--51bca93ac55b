module

public import Hilbert16.Interior.LinkKit

@[expose] public section

/-! # Residual envelopes inside an arbitrarily small compact ball -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {f : KernelArg (Q × Amplitudes m) n → ℝ} {p : Q} {e : ℝ}

theorem small_envelope (E : Profile n) (h : AnalyticAt ℝ f ((p,0),0,0)) (he : 0 < e) :
    ∃ d > (0:ℝ), d < e ∧ Nonempty (Envelope f (TwoClock.working (closedBall p d) d) d d E) := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  let d := min (r/2) (e/2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos he)
  have hh : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨d,hd,(min_le_right _ _).trans_lt (half_lt_self he),
    Envelope.construct E ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) hd hd ?_⟩
  rintro x ⟨⟨hx,ha⟩,hb,hz⟩
  apply hf
  simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨⟨(mem_closedBall.mp hx).trans_lt hh,(mem_closedBall_zero_iff.mp ha).trans_lt hh⟩,
    (mem_closedBall_zero_iff.mp hb).trans_lt hh,(abs_le.mpr hz).trans_lt hh⟩

end Hilbert16.Interior.Links

