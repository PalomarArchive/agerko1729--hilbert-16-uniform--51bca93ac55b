module

public import Hilbert16.Flags.WideField

@[expose] public section

/-! A simple root of a function in the complete signed algebra
has a representative with a uniform complex pivot on the sides. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  (w : ι → ℂ) (F : Point n (ι → ℂ) → ℂ) (c : ℂ) (A : ℝ)

structure WidePivot : Prop where
  profile : L.PivotProfile y bg w F c (L.wideFilter y bg A)
  jets : ∃ g,AnalyticAt ℂ g (lift y) ∧ g (lift y) = 0 ∧ L.TestedJets y bg A F g
  pos : 0 ≤ A

end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {f : B.Scalar} {X : B.Axis} {u : X.rest.Scalar}
local notation "η" => realCoords B.Y B.b
local notation "ζ" => incline B.Y B.b
include h

theorem Linked.wide_pivot (ht : G.AdmitsAnchors) (hf : f ∈ (G.presented bg).full) (hr : X.RootGraph f u) :
    ∃ U,D.M.LocalResolved bg ζ U ∧ U.root ∘ G.testAt =ᶠ[B.nearby] ofReal ∘ f ∧
      D.M.incoming η bg U.root ∧ ∃ c : ℝ,∀ᶠ A in atTop,D.M.WidePivot η bg (incline B.Y X.dir) U.root c A := by
  obtain ⟨U,hu,he,hc⟩ := h.represent_limit (mem hf) hr.base
  obtain ⟨c,hc',hd⟩ := hr.derivative_limit ((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby)
  have hp := h.wide_speed ht hu.signed he (0,X.dir) (mem (partials hf _)) (hd.mono_left B.ranges_le_nearby)
  rw [G.inputsCLM_ord] at hp
  refine ⟨U,hu,he,h.incoming ht he,c,?_⟩
  have hj := (hu.zone_jets (y := η)).tested (y := η) h.analytic h.symmetric
  have ha := hu.signed.zone_analytic (y := η) h.analytic h.symmetric
  filter_upwards [hp,hj,ha,eventually_ge_atTop 0] with A hp hj ha hA
  refine ⟨?_,⟨U.centerValue,hu.analytic_center,hc,hj⟩,hA⟩
  exact ⟨⟨U.centerValue,hu.analytic_center,hc,hu.core_jets (y := η)⟩,
    ⟨hu.core.at_base.2.1.filter_mono inf_le_right,ha⟩,ofReal_ne_zero.mpr hc',hp,
    le_sup_left,D.M.wide_ordinary η bg A⟩

end Hilbert16.Insertion.StateGraph


