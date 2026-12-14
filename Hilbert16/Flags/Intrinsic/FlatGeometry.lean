module

public import Hilbert16.Flags.AxisSample
public import Hilbert16.Flags.Intrinsic.Flat
public import Hilbert16.Flags.Intrinsic.RawDiagonal

@[expose] public section

/-! An affine initial graph admits a holomorphic test system at
every nearby physical input. The anchor preserves all free scales. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α}
    {G : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
local notation "L" => D.wide
local notation "Y" => ComplexSpace B.Y
local notation "Z" => B.X × B.Y
local notation "η" => realCoords B.Y B.b
local notation "C" => Profile.Columns.start (n:=D.n) (E:=B.Y)
local notation "σ" => RealProfile.axisFilter L bg RealProfile.starts η

namespace FlatState
variable (V : G.FlatState) (hg : G.Linked bg)
local notation "θ" => (D.nearbyAnchor ∘ G.free ∘ Prod.fst : Z → α)
include hg

lemma start_interior : σ ≤ (L).interiorFilter bg (incline B.Y B.b) := by
  unfold RealProfile.axisFilter
  refine iSup_le fun R => ?_
  let X : (L).ArcCenters (RealProfile.moving D.swell R ×ˢ 𝓝 η) R η :=
    ⟨fun x => x.1.1,tendsto_fst.comp tendsto_fst,fun x => x.1.2,
      (tendsto_snd.comp tendsto_fst).eventually (eventually_mem_principal (Ici (-R))),Prod.snd,tendsto_snd⟩
  exact X.interior hg.analytic hg.symmetric

include V

lemma joint_start : ∀ᶠ x in B.blurred,(L).jointPoint bg (θ x) (0,incline B.Y x.2)=V.view x := by
  have ha : Tendsto θ B.blurred D.swell := D.anchor_far G.total |>.comp (G.free_blur.comp tendsto_fst)
  filter_upwards [ha.eventually (L).eventually_ready,tendsto_snd.eventually (V.agrees hg)] with x ha hb
  have he (i) : (V.view x).1 i = (D.node i (V.phase x):ℂ) := by
    change (D.node i.rev.rev (V.phase x):ℂ)=_
    rw [Fin.rev_rev]
  have ht : (L).Balanced bg (V.view x) := by
    intro i hi
    simp_rw [he]
    rw [D.dependent hi]
    push_cast
    change _ = Complex.exp (_ + bg i (incline B.Y x.2))
    rw [hb i hi];rfl
  refine ((L).joint_balanced _ _ _).unique ht rfl fun i hi => ?_
  let b := fun j (_ : ℂ) => ((L).background j (θ x):ℂ)
  rw [he,D.free_node hi]
  change Complex.exp ((L).jointPath (θ x) bg i _) = ((G.free x.1) (D.index hi):ℂ)
  rw [(L).jointPath_free hi b,comp_apply,(L).path_anchor ha (fun _ _ => rfl) _,←Complex.ofReal_exp]
  change (Real.exp (Real.log ((L).scale i (θ x))):ℂ)=_
  rw [Real.exp_log (ha.positive i)]
  exact congrArg Complex.ofReal (D.anchor_free G.total hi (G.free x.1))

theorem geometry : G.AxisGeometry L bg η .empty RealProfile.starts C V.view σ := by
  have ha : Tendsto θ B.blurred D.swell := D.anchor_far G.total |>.comp (G.free_blur.comp tendsto_fst)
  refine AxisGeometry.of_samples C rfl ha ?_ V.view_regular ?_ ?_
  · filter_upwards [V.joint_start hg] with x hx
    change (L).jointPoint bg (θ x) (0,Complexify.lift η + (incline B.Y x.2 - Complexify.lift η))=_
    rw [add_sub_cancel];exact hx
  · refine .of_forall fun x => ?_
    change (D.W.Z (0 : Fin (D.n+1)).rev (V.phase x):ℂ)=_
    rw [Fin.rev_zero,V.terminal]
  filter_upwards [V.view_eq] with x hx i
  rw [hx];rfl

end FlatState
end Hilbert16.Insertion.StateGraph
