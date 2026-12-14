module

public import Hilbert16.Insertion.First.Transfer

@[expose] public section

/-! The normalized Taylor coefficients are analytic near the
hits before any derivative comparison has been made. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}

variable {μ : Y.box.Scalar} (j : ℕ)

theorem coefficient_analytic : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ (fun u => C.C.coeff (A.unpack (T.map u)).1 j) z := by
  have ht := tendsto_fst.comp T.forward_goes
  filter_upwards [T.smooth,ht.eventually (C.signed_coeff j).differentiated.analytic] with z hz hj
  have he : AnalyticAt ℝ (fun u => (A.unpack (T.map u)).1) z := by
    change AnalyticAt ℝ (fun u => ((T.map u).1,(A.e.symm ((T.map u).2 - A.origin)).1)) z
    exact (analyticAt_fst.comp hz).prod (analyticAt_fst.comp
      ((A.e.symm.analyticAt _).comp ((analyticAt_snd.comp hz).sub analyticAt_const)))
  exact hj.comp_of_eq he rfl

theorem smooth_normalized (hs : JetTest.Smooth Y.box μ) (hn : ∀ᶠ i in atTop, μ (Y.box.atHit i) ≠ 0) :
    JetTest.Smooth Y.box (T.normalized μ j) := by
  filter_upwards [Y.box.hits.eventually (T.coefficient_analytic j),hs,hn] with i hi hj he
  exact hi.div (hj.pow _) (pow_ne_zero _ he)

theorem smooth_absolute : JetTest.Smooth Y.box (T.absCoeff j) :=
  T.smooth_normalized j (Y.box.hits.eventually T.roots.core.analytic) (.of_forall fun _ => (T.pos _).ne')

theorem smooth_weight (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ) :
    JetTest.Smooth Y.box (T.normalized μ j) := by
  have hs := GraphRules.Signed.intro Y.graph Y.good hμ
  exact T.smooth_normalized j (Y.box.hits.eventually hs.differentiated.analytic)
    (Y.box.hits.eventually ((hs.nonvanishing hm).filter_mono Y.box.ranges_le_nearby))

end Finish
end Vertex.Centre
end Hilbert16.Insertion

