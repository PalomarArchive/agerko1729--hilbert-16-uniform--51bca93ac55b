module

public import Hilbert16.Flags.Intrinsic.FlatGeometry
public import Hilbert16.Flags.Intrinsic.Repoint
public import Hilbert16.Flags.Intrinsic.RecordSymmetry

@[expose] public section

/-! Initialization on an affine graph. The analytic physical
coordinate map agrees as a germ with the given graph. -/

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

namespace Folio

def firstCollection {M : ℝ} (hc : (L).FreezeContext M η bg) : Collection (D:=D) bg where
  τ := PanelGate D.swell
  m := atTop
  regs := fun t => ((RealProfile.rawTriple L bg η .empty RealProfile.starts (Profile.empty.ordinary L bg)).register t).observed hc
  accepts := fun m => (RealProfile.rawTriple_first m).mono fun _ ht => Register.Fewer.observed_first hc ht

variable {M : ℝ} {V : G.FlatState}

theorem first_record (h : G.AxisGeometry L bg η .empty RealProfile.starts C V.view σ)
    (hr : RealProfile.Readiness L bg η .empty RealProfile.starts M) :
    start G bg (firstCollection hr.context) = (record h hr).repoint (G.pointAt (incline B.Y) Prod.snd) := by
  unfold start repoint record firstCollection
  simp only [Profile.Columns.embed_start]

theorem affine_start (h : G.AffineState) :
    ∃ (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ),G.Linked bg ∧
      RealProfile.axisFilter L bg RealProfile.starts η ≤ (L).interiorFilter bg (incline B.Y B.b) ∧
      ∃ (M : ℝ) (V : G.FlatState),
        G.AxisGeometry L bg η .empty RealProfile.starts C V.view (RealProfile.axisFilter L bg RealProfile.starts η) ∧
        RealProfile.Readiness L bg η .empty RealProfile.starts M := by
  obtain ⟨V⟩ := h.flat
  obtain ⟨bg,hb⟩ := V.linked
  obtain ⟨M,hM⟩ := (L).exists_fixed
  exact ⟨bg,hb,FlatState.start_interior hb,M,V,V.geometry hb,
    RealProfile.Readiness.empty ⟨hM,hb.analytic,hb.symmetric⟩⟩

end Folio
end Hilbert16.Insertion.StateGraph
