module

public import Hilbert16.Implicit.Seam
public import Hilbert16.Insertion.ReplayCost
public import Hilbert16.Insertion.ThickShift

@[expose] public section

/-! A short segment at fixed projected free input stays in the
workspace ranges. All mixed derivatives can be moved along it. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Metric

namespace Workspace
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {c : W.slots.V × W.P} {x y : ℕ → W.Inputs}

theorem along_segment (hx : Tendsto x atTop (W.ranges c))
    (he : ∀ᶠ i in atTop, W.project (x i).1 = W.project (y i).1)
    (hd : Tendsto (fun i => x i - y i) atTop (𝓝 0)) :
    Tendsto Prod.snd (over atTop (fun i => segment ℝ (x i) (y i))) (W.ranges c) := by
  let s := fun i => segment ℝ (x i) (y i)
  let t := fun q : ℕ × W.Inputs => q.2 - x q.1
  have hb : ∀ᶠ q in over atTop s, ‖t q‖ ≤ ‖x q.1 - y q.1‖ := by
    apply over_iff.mpr
    refine Eventually.of_forall fun i z hz => ?_
    have ht : z ∈ closedBall (x i) ‖x i - y i‖ :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm,norm_sub_rev]) hz
    exact (dist_eq_norm _ _).symm.le.trans ht
  have ht : Tendsto t (over atTop s) (𝓝 0) := by
    apply squeeze_zero_norm' hb
    simpa only [norm_zero,comp_def] using hd.norm.comp (Reexpansion.base atTop s)
  have h := hx.comp (Reexpansion.base atTop s)
  have hf := D.box.drift_add.comp (((tendsto_fst.comp h).mono_right inf_le_left).prodMk ht.fst_nhds)
  have ho := (tendsto_snd.comp h).add ht.snd_nhds
  rw [Prod.snd_zero,add_zero] at ho
  have hp := tendsto_comap_iff.mp ((tendsto_fst.comp h).mono_right inf_le_right)
  have hu : Tendsto (fun q : ℕ × W.Inputs => q.2.1) (over atTop s) (comap W.project B.box.free) := by
    apply tendsto_comap_iff.mpr
    refine hp.congr' (over_iff.mpr ?_)
    filter_upwards [he] with i hi
    rintro z ⟨a,b,_,_,hab,rfl⟩
    change W.project (x i).1 = W.project (a • (x i).1 + b • (y i).1)
    rw [map_add,map_smul,map_smul,← hi,← add_smul,hab,one_smul]
  exact (tendsto_inf.mpr ⟨hf.congr' (Eventually.of_forall fun (q : ℕ × W.Inputs) => add_sub_cancel (x q.1).1 q.2.1),hu⟩).prodMk
    (ho.congr' (Eventually.of_forall fun (q : ℕ × W.Inputs) => add_sub_cancel (x q.1).2 q.2.2))
end Workspace

variable {l : Filter V} {f : V → E} {x y : ℕ → V} {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop)
    (ht : Tendsto Prod.snd (over atTop (fun i => segment ℝ (x i) (y i))) l)
include hu ht
theorem Core.step_bound (h : Core l f) : Implicit.StepBound atTop u x y f := by
  intro d hd
  let s := fun i => segment ℝ (x i) (y i)
  obtain ⟨M,hM⟩ := h.diff.value
  have hr := Implicit.Rate.bounded (hu.comp (Reexpansion.base atTop s)) (ht.eventually hM)
  exact over_iff.mp ((ht.eventually (h.analytic.mono fun _ hh => hh.differentiableAt)).and (hr d hd))

theorem Core.steps (h : Core l f) (k : ℕ) : Implicit.Steps atTop u x y k f := by
  induction k generalizing E with
  | zero => exact h.step_bound hu ht
  | succ k ih => exact ⟨h.step_bound hu ht,ih h.diff⟩

end Hilbert16.Insertion
