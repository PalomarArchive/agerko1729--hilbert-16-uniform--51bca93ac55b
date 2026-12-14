module

public import Hilbert16.Interior.LinkUniformSmall
public import Hilbert16.Interior.LinkScaleRatio

@[expose] public section

/-! # A displaced cluster family for clocks with distinct leading scales -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior.Links
open Flags Flags.Layout Elimination Transfer.Cluster
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {f g : C.box.Scalar} (H : Bridge.Clock C f) (K : Bridge.Clock C g)
  (v w : X →L[ℝ] ℝ)

def alternate (I : Set (Ordinary C X)) : (view H I).Clock :=
  ⟨K.a,extra K w,fun x _ => analytic_extra K w x,fun j _ => K.support j⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {ι : Type} {M : Letters ι} {J : Set Y} (F : Transfer.Cluster.Family M J)
  {R : Residue.Grid} {k : Ordinary C X → Y} {e : ℝ}

theorem ordered_clock (he : K.r < H.r) (hs : Split C H.r K.r) (hR : F.Small R) (he' : F.Reach e)
    (hk : AnalyticAt ℂ k (center C X)) (hj : k (center C X) ∈ J) :
    ∃ a, C.layout.UniformAction (center C X)
      (fun x => F.endpt ((action K w x/action H v x,action H v x),k x.2)) a := by
  obtain ⟨t,ht,hd,hs⟩ := hs
  let x := center C X
  let I := interior {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hm : I ∈ 𝓝 x := interior_mem_nhds.mpr (hk.eventually_analyticAt.and (hk.continuousAt.eventually (F.openJ.mem_nhds hj)))
  let D := F.reindex (V := I) isOpen_interior (fun _ h => (interior_subset h).1) (fun _ h => (interior_subset h).2)
  let P : Layout.SmallSlope (view H I) D :=
    ⟨K.r,he,K.support _ K.pos.ne',principal H v I,alternate H K w I,H.a H.r,K.a K.r,H.pos,K.pos,
      R,hR.rates,hR.fast⟩
  have ha : P.Saturated t := ⟨ht,hd,hs⟩
  have hh : D.Reach e := ⟨he'.pos,fun _ h => he'.fits _ (interior_subset h).2⟩
  exact ⟨_,P.uniform hm ha hh⟩

end Hilbert16.Interior.Links

