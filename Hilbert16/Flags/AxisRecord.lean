module

public import Hilbert16.Flags.Variations.Observed
public import Hilbert16.Flags.Intrinsic.AxisRing
public import Hilbert16.Flags.AxisGeometry

@[expose] public section

/-! The register at a gate reads all moving and individual
families belonging to a triangular profile. -/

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

def record : G.Folio ι where
  y := y
  bg := bg
  «ρ» := C.embed D.wide bg y
  analytic := h.center ▸ C.analytic hr.ready
  view := view
  τ := PanelGate D.swell
  m := atTop
  regs := fun t => ((RealProfile.rawTriple D.wide bg y P g (P.ordinary D.wide bg)).register t).observed hr.context

lemma record_center : (record h hr).center = Complexify.lift y := by
  change ρ a₀ = _
  rw [←h.center,C.center hr.ready]

lemma record_checked {q : ℕ} {U : Tree D.n Y q} (hu : (record h hr).Fits U) :
    ∃ t : PanelGate D.swell,((G₀).register t).panel.Checked U := by
  have he : ∀ᶠ t in atTop,(((G₀).register t).observed hr.context).panel.Checked U := hu.checked
  obtain ⟨t,ht⟩ := he.exists
  exact ⟨t,(((G₀).register t).extra_observed hr.context).checked ht⟩

end Folio
end Hilbert16.Insertion.StateGraph



