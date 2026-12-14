module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Reexpansion.Uniform
public import Hilbert16.Reexpansion.Shift

@[expose] public section

/-! A moving segment remains on the same fibre at negligible distance. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
namespace Horizontal
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ E']

abbrev span (x y : ι → V × E) (i : ι) := segment ℝ (x i) (y i)

theorem inside (h : Horizontal L x y) :
    Horizontal (overFloor L (span x y)) Prod.snd (y ∘ Prod.fst) := by
  constructor
  · apply over_iff.mpr
    filter_upwards [h.free] with i he z hz
    exact (((convex_singleton (y i).1).prod convex_univ).segment_subset
      ⟨he,mem_univ _⟩ ⟨rfl,mem_univ _⟩ hz).1
  · apply (h.error.pull (base l (span x y))).of_le
    apply over_iff.mpr
    refine .of_forall fun i z hz => ?_
    have hh := (convex_closedBall (y i) (dist (x i) (y i))).segment_subset
      (show x i ∈ Metric.closedBall (y i) _ from Metric.mem_closedBall.mpr le_rfl)
      (Metric.mem_closedBall_self dist_nonneg) hz
    simpa only [Metric.mem_closedBall,dist_eq_norm,Function.comp_apply] using hh

theorem along (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a))
    {f : V × E → E'} (hf : ∀ᶠ z in r ×ˢ 𝓝 a, DifferentiableAt ℝ f z)
    (hm : (overFloor L (span x y)).Moderate (fderiv ℝ f ∘ Prod.snd)) :
    L.Negligible (fun i => f (x i) - f (y i)) := by
  have ht := h.inside.goes (hy.comp (base l (span x y)))
  apply Step.move (g:=fun _ => f) _ h.error
  obtain ⟨n,hn⟩ := hm.coeff_one
  refine ⟨_,(L.visible_r.pow n).inverse,?_⟩
  filter_upwards [over_iff.mp (ht.eventually hf),over_iff.mp hn,L.pos] with i hd hi hp z hz
  refine ⟨hd _ hz,?_⟩
  rw [← one_div,le_div_iff₀ (pow_pos hp n)]
  exact hi _ hz

end Horizontal
end Hilbert16.Insertion
