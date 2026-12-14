module

public import Hilbert16.Insertion.PivotDiff
public import Hilbert16.Insertion.CoreCoord

@[expose] public section

/-! A finite differential expression for re-expanding a leaf from
the current graph to a derivative centre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)

def changePivot (z : B.X × B.Y) := ((A.unpack z).1,pivot C z)
def freeze (z : B.X × B.Y) := StateGraph.embed C (A.unpack z).1

def rebuild (f : B.Scalar) (N : ℕ) (z : B.X × B.Y) :=
  ∑ j ∈ Finset.range N, ((-pivot C z)^j / j.factorial) * iterate C f j z

theorem change_goes : Tendsto (changePivot C) B.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (tendsto_fst.comp A.unpack_limit).prodMk (A.root_contact C).base

theorem change_formula (h : Core B.ranges (pivot C)) :
    ∃ (L : B.X × B.Y →L[ℝ] (B.X × A.E) × ℝ) (g : B.X × B.Y → (B.X × A.E) × ℝ),
      Core B.ranges g ∧ changePivot C = fun z => L z + g z := by
  let J := (ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap
  let H := (ContinuousLinearMap.fst ℝ B.X B.Y).prod (J.comp (ContinuousLinearMap.snd ℝ B.X B.Y))
  refine ⟨H.prod 0,_,(Core.const (0,-J A.origin)).pair h,?_⟩
  funext z
  change ((z.1,J (z.2 - A.origin)),pivot C z) = ((z.1 + 0,J z.2 + -J A.origin),0 + pivot C z)
  rw [map_sub,sub_eq_add_neg,add_zero,zero_add]

theorem change_recover (h : Core B.ranges (pivot C)) :
    ∀ᶠ z in B.nearby, changePivot C z ∈ C.chart.U ∧ realize C (changePivot C z) = z := by
  have ha : ∀ᶠ z in B.ranges, ContinuousAt (changePivot C) z := by
    obtain ⟨L,g,hg,he⟩ := change_formula C h
    rw [he]
    exact hg.analytic.mono fun _ h => L.continuous.continuousAt.add h.continuousAt
  have he : Continuous (fun z : B.X × B.Y => (A.unpack z).2) := by
    change Continuous (fun z : B.X × B.Y => (A.e.symm (z.2-A.origin)).2)
    exact continuous_snd.comp (A.e.symm.continuous.comp (continuous_snd.sub continuous_const))
  apply eventually_bind.mpr
  filter_upwards [ha,(change_goes C).eventually C.chart.large,
    (tendsto_snd.comp A.unpack_limit).eventually (Metric.ball_mem_nhds _ C.chart.pos)] with z hz ht hv
  filter_upwards [hz.eventually (C.chart.box.openSet.eventually_mem ht),
    he.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hv)] with w hw hu
  refine ⟨hw,?_⟩
  have hf : vertical (A.field F) (m-1) (A.unpack w) = pivot C w := by
    rw [← A.jets,comp_apply,A.put_unpack]
  exact (congrArg A.put (C.chart.recover hw (Metric.ball_subset_closedBall hu) hf)).trans (A.put_unpack _)

theorem rebuild_near (h : Core B.ranges (pivot C)) {f : B.Scalar} (hf : Core B.ranges f) (N : ℕ) :
    (reverse (f ∘ realize C)).approximation N ∘ changePivot C =ᶠ[B.nearby] rebuild C f N := by
  have hk := eventually_bind.mpr (h.analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hv := eventually_bind.mpr (hf.analytic.mono fun _ hz => hz.eventually_analyticAt)
  filter_upwards [change_recover C h,hk,hv] with z hz hk hv
  rw [comp_apply,Reexpansion.Segment.coefficients]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (reverse (f ∘ realize C)).derivative j (changePivot C z) = _
  rw [derivative_tower C j hz.1 (by rwa [hz.2]) (by rwa [hz.2]),hz.2]
  rfl

theorem freeze_eq (f : B.Scalar) :
    (reverse (f ∘ realize C)).goal ∘ changePivot C = f ∘ freeze C := by
  funext z; rw [comp_apply,reverse.eq]; rfl

end Hilbert16.Insertion
