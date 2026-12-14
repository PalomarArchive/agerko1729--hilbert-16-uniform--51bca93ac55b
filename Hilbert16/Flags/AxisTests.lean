module

public import Hilbert16.Flags.AxisReal

@[expose] public section

/-! The tests of a triangular register imply the
first-coefficient alternative on its real graph. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
local notation "Y" => (ι→ℂ)
local notation "Z" => B.X × B.Y
local notation "a₀" => incline B.Y B.b
local notation "b" => P.ordinary L bg
local notation "ρ" => C.embed L bg y
local notation "J" => ρ '' O
local notation "G₀" => RealProfile.rawTriple L bg y P g b
local notation "F" => GateRegister.register (GateTriple.toGateRegister G₀) t

namespace AxisGeometry
variable [l.NeBot] (h : G.AxisGeometry L bg y P g C view s)
    (hr : RealProfile.Readiness L bg y P g M) (hv : ((RealProfile.rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits (C.embed L bg y '' O) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b))
include h hr hv ho

theorem tested (hc : IsPreconnected O) (ha : AnalyticOnNhd ℂ ρ O)
    (he : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) : G.SeamTests V ρ O f := by
  refine ⟨h.radial_tests hr hv ho hc ha,fun d u => ?_⟩
  obtain ⟨hu,hu'⟩ := h.normal he hf u
  exact ⟨_,hu,hu',h.read hr hv ho he d u⟩

theorem tests (he : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) : ∃ O,G.SeamTests V ρ O f := by
  have ha : AnalyticAt ℂ ρ a₀ := h.center ▸ C.analytic hr.ready
  obtain ⟨r,hr',hu⟩ := Metric.mem_nhds_iff.mp (inter_mem ho ha.eventually_analyticAt)
  let Q := ball a₀ r
  have hO : Q ⊆ O := fun _ hx => (hu hx).1
  have hQ : AnalyticOnNhd ℂ ρ Q := fun _ hx => (hu hx).2
  exact ⟨Q,h.tested hr (⟨hv.legal.restrict (image_mono hO),hv.checked⟩) (ball_mem_nhds _ hr')
    (convex_ball _ _).isPreconnected hQ he hf⟩

end AxisGeometry
end Hilbert16.Insertion.StateGraph

