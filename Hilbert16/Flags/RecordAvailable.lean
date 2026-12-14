module

public import Hilbert16.Flags.ProfileSaved
public import Hilbert16.Flags.AxisResult

@[expose] public section

/-! Equivalence of fitting an observed graph and acceptance
by a single gate around the terminal ordinary projection. -/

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

variable {q : B.Y→ℝ}
local notation "F'" => record h hr
local notation "x₀" => Complexify.lift y
local notation "σ" => RealProfile.axisFilter L bg g y

theorem record_available (hf : (F').Fits V) : hr.Available V := by
  obtain ⟨O,ho,hO⟩ := hf.legal
  have hj : b ⁻¹' (ρ '' O) ∈ 𝓝 x₀ := h.domain hr ho
  have he : ∀ᶠ t in atTop,(hr.gate t).panel.Checked V := hf.checked
  obtain ⟨t,ht⟩ := he.exists
  exact ⟨_,hj,t,hO,ht⟩

theorem record_fits (hf : hr.Available V) : (F').Fits V := by
  obtain ⟨K,hK,t,ht⟩ := hf
  let O := ρ ⁻¹' K
  have he : Tendsto (C.window y) (𝓝 a₀) (𝓝 x₀) := by
    have hw := (C.window_analytic y a₀).continuousAt.tendsto
    rw [show C.window y a₀=x₀ by rw [←h.center,C.window_center]] at hw
    exact hw
  refine ⟨⟨O,he hK,ht.legal.restrict (image_preimage_subset _ _)⟩,?_⟩
  change ∀ᶠ u in atTop,(hr.gate u).panel.Checked V
  exact (eventually_ge_atTop t).mono fun _ hu => (hr.fewer hu).checked ht.checked

end Folio
end Hilbert16.Insertion.StateGraph
