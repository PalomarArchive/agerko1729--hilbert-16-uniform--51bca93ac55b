module

public import Hilbert16.Insertion.Workspace
public import Hilbert16.Insertion.ThickBall

@[expose] public section

/-! Control on an entire shrinking ball in the independent
directions which leave the calling point fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

open Metric

theorem _root_.Hilbert16.Elimination.Box.drift_add (D : Box) :
    Tendsto (fun p : D.X × D.X => p.1 + p.2) (D.drift ×ˢ 𝓝 0) D.drift := by
  rw [show D.drift ×ˢ 𝓝 (0:D.X) = map (Prod.map D.translate id) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 0) from prod_map_left _ _ _,
    tendsto_map'_iff]
  let l := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:D.X)) ×ˢ 𝓝 (0:D.X)
  have ht : Tendsto (fun p : (ℕ × D.X) × D.X => p.1.2 + p.2) l (𝓝 0) := by
    simpa only [zero_add,comp_apply] using (tendsto_snd.comp tendsto_fst : Tendsto _ l (𝓝 (0:D.X))).add tendsto_snd
  refine ((tendsto_map (f := D.translate)).comp ((tendsto_fst.comp tendsto_fst).prodMk ht)).congr' ?_
  exact Eventually.of_forall fun _ => (add_assoc _ _ _).symm

namespace Workspace
variable {α : Type} {D : System α} (W : Workspace B D) {c : W.slots.V × W.P}
  {ι : Type*} {l : Filter ι} {x h : ι → W.Inputs}

theorem displaced (hx : Tendsto x l (W.ranges c)) (hh : Tendsto h l (𝓝 0))
    (hz : ∀ᶠ i in l, W.original (h i) = 0) : Tendsto (fun i => x i + h i) l (W.ranges c) := by
  have hu := tendsto_fst.comp hx
  have ha := D.box.drift_add.comp ((hu.mono_right inf_le_left).prodMk hh.fst_nhds)
  have hb := tendsto_comap_iff.mp (hu.mono_right inf_le_right)
  have hd : Tendsto (fun i => (x i).1 + (h i).1) l W.free := by
    refine tendsto_inf.mpr ⟨ha,tendsto_comap_iff.mpr (hb.congr' ?_)⟩
    filter_upwards [hz] with i hi
    have he : W.project (h i).1 = 0 := congrArg Prod.fst hi
    exact (by rw [map_add,he,add_zero] : W.project (x i).1 = W.project ((x i).1 + (h i).1))
  have ht := (tendsto_snd.comp hx).add hh.snd_nhds
  rw [Prod.snd_zero,add_zero] at ht
  exact hd.prodMk ht

def fibre (x : W.Inputs) (r : ℝ) := closedBall x r ∩ {y | W.original y = W.original x}

theorem convex (x : W.Inputs) (r : ℝ) : Convex ℝ (W.fibre x r) :=
  (convex_closedBall _ _).inter ((convex_singleton _).linear_preimage W.original.toLinearMap)

theorem reaches (hx : Tendsto x l (W.ranges c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (over l (fun i => W.fibre (x i) (r i))) (W.ranges c) := by
  let d := fun q : ι × W.Inputs => q.2 - x q.1
  let s := fun i => W.fibre (x i) (r i)
  have hb : ∀ᶠ q in over l s, q.2 ∈ s q.1 := over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  have ht : Tendsto d (over l s) (𝓝 0) := squeeze_zero_norm'
    (hb.mono fun _ h => by rw [show ‖d _‖ = _ from (dist_eq_norm _ _).symm]; exact h.1) (hr.comp (Reexpansion.base l s))
  have hz : ∀ᶠ q in over l s, W.original (d q) = 0 :=
    hb.mono fun q h => by rw [show d q = _ - _ from rfl,map_sub,show W.original _ = _ from h.2,sub_self]
  exact (W.displaced (hx.comp (Reexpansion.base l s)) ht hz).congr' (Eventually.of_forall fun _ => add_sub_cancel _ _)

end Workspace
end Hilbert16.Insertion
