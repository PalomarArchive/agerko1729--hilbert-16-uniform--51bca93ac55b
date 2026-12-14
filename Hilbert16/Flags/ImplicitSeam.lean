module

public import Hilbert16.Flags.SimpleArc

@[expose] public section

/-! A unique solution inside a moving trial disc is
holomorphic also where the radius vanishes. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {H : E × ℂ → ℂ} {s q : E → ℂ} {r : E → ℝ} {x : E}

theorem trial_analytic (ha : AnalyticAt ℂ H (x,s x)) (hd : deriv (fun t => H (x,t)) (s x) ≠ 0)
    (hq : ContinuousAt q x) (hr : ContinuousAt r x)
    (hs : ∀ᶠ y in 𝓝 x,dist (s y) (q y) ≤ r y/2 ∧ H (y,s y) = 0 ∧
      ∀ t,dist t (q y) ≤ r y → H (y,t) = 0 → t = s y) :
    AnalyticAt ℂ s x := by
  have hu := hs.self_of_nhds
  obtain ⟨d,hd,g,hg,hg',ht⟩ := Transfer.RootContour.simple_implicit ha hu.2.1 hd one_pos
  apply hg'.congr
  by_cases he : r x ≤ 0
  · have hu' : s x = q x := dist_le_zero.mp (hu.1.trans (by linarith))
    have hv : ∀ᶠ y in 𝓝 x,r y/2+dist (q y) (s x) < d :=
      ((hr.div_const _).add (hq.dist continuousAt_const)).eventually_lt continuousAt_const (by
        change r x/2+dist (q x) (s x) < d
        rw [hu',dist_self]
        linarith [hd.1])
    filter_upwards [hs,ht,hv] with y hy ht hv
    have hq : dist (s y) (s x) ≤ d := by linarith [dist_triangle (s y) (q y) (s x),hy.1]
    exact (ht.unique _ hq hy.2.1).symm
  have hv : ∀ᶠ y in 𝓝 x,dist (g y) (q y) < r y := (hg'.continuousAt.dist hq).eventually_lt hr (by
    change dist (g x) (q x) < r x
    rw [hg]
    exact hu.1.trans_lt (half_lt_self (lt_of_not_ge he)))
  exact ((hs.and ht).and hv).mono fun y h => h.1.1.2.2 _ h.2.le h.1.2.zero

end Hilbert16.Flags

