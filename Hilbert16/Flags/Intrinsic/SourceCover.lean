module

public import Hilbert16.Flags.Intrinsic.Protocol
public import Hilbert16.Flags.Intrinsic.Source

@[expose] public section

/-! Source functions replay on every affine enlargement as expressions
with displaced jets in the target layout. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {bg} {p : J.X × J.Y → B.X × B.Y}
  {f : B.X × B.Y → ℂ}

theorem Source.covered (hf : G.Source f) (hh : H.Linked bg) (P : G.chart.Cover H.chart p) :
    H.InitialValue bg (f ∘ p) := by
  induction hf with
  | @input F g h =>
    have hv := h.jetMapped (rateMap P) (rateMap_faithful P) hh.analytic P.analytic P.base
    exact (InitialValue.input hv).congr ((rateMap_matches P).fun_comp F)
  | constant c => exact .constant c
  | real h => exact .ordinary (P.regular_pull.regular G.scales_analytic H.scales_analytic h)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr (he.comp_tendsto P.ambient)

end Hilbert16.Insertion.StateGraph
