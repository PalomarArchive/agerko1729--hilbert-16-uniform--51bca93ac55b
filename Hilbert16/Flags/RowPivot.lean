module

public import Hilbert16.Flags.SlopeSlice
public import Hilbert16.Flags.SpanEstimate

@[expose] public section

/-! The two signed presentations needed for
linearization of uncharged intermediate rows. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  (w : ι → ℝ) (U V : Tree n (ι → ℂ) (n+1)) (c : ℂ) (A : ℝ)

structure RowPivot : Prop where
  outer : L.WidePivot y bg (lift w) U.root c A
  value : L.LocalResolved bg (lift y) U
  speed : L.LocalResolved bg (lift y) V
  base : U.centerValue (lift y) = 0
  axis : L.SameAxis bg y V.root (L.forced bg (0,lift w) U.root)
  row : L.TestedSpans y bg A U
  slope : L.TestedSpans y bg A V

end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} {X : B.Axis} {u : X.rest.Scalar}
local notation "η" => realCoords B.Y B.b
local notation "ζ" => incline B.Y B.b
include h

theorem Linked.row_pivot (ht : G.AdmitsAnchors) (hf : f ∈ (G.presented bg).full) (hr : X.RootGraph f u) :
    ∃ U V,U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧ D.M.incoming η bg U.root ∧
      ∃ c : ℝ,∀ᶠ A in atTop,D.M.RowPivot η bg (realCoords B.Y X.dir) U V c A := by
  obtain ⟨U,hu,he,hi,c,hp⟩ := h.wide_pivot ht hf hr
  obtain ⟨d,_,hd⟩ := hr.derivative_limit ((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby)
  obtain ⟨V,hv,_,hv'⟩ := h.axis_partial ht hu.signed he (0,X.dir) (mem (partials hf _)) (hd.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hv'
  have : B.ranges.NeBot := B.hits.neBot
  have hz := tendsto_nhds_unique (((hu.core.at_base.2.2.comp h.probe.interior).congr' he).mono_left B.ranges_le_nearby)
    (continuous_ofReal.continuousAt.tendsto.comp hr.base)
  refine ⟨U,V,he,hi,c,?_⟩
  filter_upwards [hp,(hu.span_jets (y := η)).tested (y := η) h.analytic h.symmetric,
    (hv.span_jets (y := η)).tested (y := η) h.analytic h.symmetric] with A hp h₁ h₂
  exact ⟨hp,hu,hv,hz,hv',h₁,h₂⟩

end Hilbert16.Insertion.StateGraph

