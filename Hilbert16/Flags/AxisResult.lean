module

public import Hilbert16.Flags.AxisTests
public import Hilbert16.Flags.AxisRecord
public import Hilbert16.Flags.AxisSample

@[expose] public section

/-! Leading order or exact vanishing for the full
real graph of a regular triangular system. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} 
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
local notation "L" => D.wide
local notation "Y" => (ι→ℂ)
local notation "Z" => B.X × B.Y
local notation "a₀" => incline B.Y B.b
local notation "b" => P.ordinary L bg
local notation "ρ" => C.embed L bg y
local notation "J" => ρ '' O
local notation "G₀" => RealProfile.rawTriple L bg y P g b
local notation "F" => GateRegister.register (GateTriple.toGateRegister G₀) t
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr

theorem record_real (hh : (record h hr).OnAxis s V)
    (he : V.root ∘ (record h hr).view =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    ∃ O,G.SeamTests V (record h hr).ρ O f := by
  obtain ⟨O,ho,h₁⟩ := hh.1.legal
  obtain ⟨t,h₂⟩ := record_checked h hr hh.1
  exact h.tests hr (t:=t) ⟨h₁,h₂⟩ ho hh.2 he

theorem record_reports : G.Reports ((record h hr).axisRing s) := by
  intro f hf
  obtain ⟨V,hV,he⟩ := Box.GermRing.mem hf
  exact (record_real h hr hV he).choose_spec.report

end Folio
end Hilbert16.Insertion.StateGraph
