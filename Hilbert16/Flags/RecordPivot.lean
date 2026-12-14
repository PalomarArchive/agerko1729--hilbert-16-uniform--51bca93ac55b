module

public import Hilbert16.Flags.RegularSignal
public import Hilbert16.Flags.RecordSlope
public import Hilbert16.Flags.Intrinsic.RecordSymmetry
public import Hilbert16.Flags.Intrinsic.AxisOperation

@[expose] public section

/-! The symmetric average is a pilot whose physical values
equal the given real equation. Its ordinary slope is the
ordinary limiting jet of that equation. -/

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
variable (hs : s=RealProfile.axisFilter D.wide bg g y)
include hs

theorem record_pivot (d : B.Y) (hf : f∈((F').axisRing s).ring) (hl : B.Limits f q)
    (hz : q B.b=0) (hu : axial q 1 d B.b≠0) :
    ∃ V : Tree D.n Y (D.n+1),(F').Fits V ∧ (V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧
      RealProfile.RegularSignal L bg y P g (retract (C.inc (incline B.Y d))) V (axial q 1 d B.b) := by
  have hm := record_mirrored h hr hs
  have ht := record_axisTests h hr hs
  have hstar : Tendsto star s s := by rw [hs];exact hr.axis_star
  obtain ⟨U,hU,hc,he,_⟩ := ht.bounded hf hl.values
  have hv : (F').OnAxis s U.pilot := hU.reflectMix hm hstar _ _
  have he' := hm.read he
  obtain ⟨O,ho⟩ := ht.real hv he'
  have h₀ : U.pilot.centerValue (F').center=(q B.b:ℂ) := ho.value hl.values
  rw [hz,Complex.ofReal_zero,record_center] at h₀
  have hc' : U.pilot.Clean := hc.reflectMix _ _
  refine ⟨U.pilot,hv.1,he',hc',hs ▸ hv.2,U.pilot_layers _,hr.tip.pilot hc _,h₀,?_,hu⟩
  rw [C.real d]
  exact record_slope h hr hv hc' he' hl d

theorem record_simple {A : B.Axis} (hf : f∈((F').axisRing s).ring) (hl : B.Limits f q) (ho : A.Order q 1) :
    ∃ V : Tree D.n Y (D.n+1),(F').Fits V ∧ (V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧
      RealProfile.RegularSignal L bg y P g (retract (C.inc (incline B.Y (A.e (0,1))))) V
        (axial q 1 (A.e (0,1)) B.b) := by
  obtain ⟨hz,hn⟩ := axial_regular hl ho
  exact record_pivot h hr hs _ hf hl hz hn

end Folio
end Hilbert16.Insertion.StateGraph


