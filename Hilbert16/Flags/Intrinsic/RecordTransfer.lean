module

public import Hilbert16.Flags.Intrinsic.RecordControls
public import Hilbert16.Flags.Intrinsic.Repoint
public import Hilbert16.Flags.ProfileSaved

@[expose] public section

/-! Transport in an ordinary graph neighbourhood suffices
for the physical replay. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α ι : Type} [Fintype ι] {D : System α} {B : Box} {T : Parameter}
  {G : StateGraph D B} {H : StateGraph D (T.box B)} {f : (T.box B).Scalar} {u : B.Scalar}
  {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {P : Profile D.n ι} {C : P.Columns (B.Y × ℝ)} {y : ι→ℝ}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {view : B.X × (B.Y × ℝ) → Point D.n (ι→ℂ)}
  {A : Tree D.n (ι→ℂ) (D.n+1)} {c : ℝ} {M : ℝ}
local notation "L" => D.wide
local notation "σ" => RealProfile.axisFilter L bg g y
local notation "F" => RealProfile.field L bg g A
local notation "v" => C.vertical
local notation "Q" => P.step (Complexify.lift v) A
local notation "g'" => RealProfile.inheritState v F g
local notation "σ'" => RealProfile.axisFilter L bg g' y
local notation "V" => B.X × B.Y
variable (h : H.AxisGeometry D.wide bg y P g C view (RealProfile.axisFilter D.wide bg g y))
    (hr : RealProfile.Readiness D.wide bg y P g M)
    {k : α → ℂ × (ι→ℂ) → ι→ℂ} {N : ℝ} {newView : B.X × B.Y → Point D.n (ι→ℂ)}
    (h' : G.AxisGeometry D.wide bg y (P.step (Complexify.lift C.vertical) A) k (C.step A) newView
      (RealProfile.axisFilter D.wide bg k y))
    (hr' : RealProfile.Readiness D.wide bg y (P.step (Complexify.lift C.vertical) A) k N)
local notation "b" => P.ordinary L bg
local notation "r" => RealProfile.rawTriple L bg y P g b
local notation "r'" => RealProfile.rawTriple L bg y Q k (Profile.ordinary Q L bg)
local notation "ρ" => C.embed L bg y
local notation "ρ'" => Profile.Columns.embed (C.step A) L bg y
local notation "a₀" => incline (B.Y × ℝ) (B.b,T.c)
local notation "x₀" => Complexify.lift y

namespace Folio
include h hr h' hr'

theorem record_transfers
    (hw : ∀ O ∈ 𝓝 a₀,∀ᶠ t in atTop,∃ z : PanelGate D.swell,∃ J ⊆ ρ '' O,Set.preimage b J ∈ 𝓝 x₀ ∧
      (hr.gate t).panel.Transports (hr'.gate z).panel J J (D.n+1)) :
    (record h hr).Transfers (record h' hr') := by
  intro O hO
  have ht := ((C.step A).analytic («L»:=L) (bg:=bg) hr'.ready).continuousAt.tendsto
  rw [Profile.Columns.center _ hr'.ready] at ht
  have hp := C.step_project («L»:=L) (bg:=bg) hr.ready hr'.ready
  change ∀ᶠ t : PanelGate D.swell in atTop,∃ K ∈ 𝓝 (incline B.Y B.b),∃ Z : (L).Register bg y,
    (hr.gate t).panel.Transports Z.panel (ρ '' O) (ρ' '' K) (D.n+1) ∧
      ∀ᶠ s in atTop,(hr'.gate s).Refines Z
  filter_upwards [hw O hO] with t hu
  obtain ⟨z,J,hJ,hU,hZ⟩ := hu
  have hk : Set.preimage ρ' J ∈ 𝓝 (incline B.Y B.b) := by
    rw [←h'.center]
    filter_upwards [ht.eventually hU,hp] with x hx he
    change ρ' x ∈ J
    rw [← he]
    exact hx
  refine ⟨_,hk,hr'.gate z,?_,(eventually_ge_atTop z).mono fun _ hs => (hr'.fewer hs).refines⟩
  intro U hU
  obtain ⟨W,hW,he⟩ := hZ U ⟨hU.legal.restrict hJ,hU.checked⟩
  exact ⟨W,⟨hW.legal.restrict (image_preimage_subset ..),hW.checked⟩,he⟩

theorem record_pulls (hp : G.RealPivot T H f u)
    (he : newView =ᶠ[B.nearby] view ∘ T.sectionAt u)
    (hw : (record h hr).Transfers (record h' hr')) :
    (record h hr).AxisPulls σ (record h' hr') (RealProfile.axisFilter L bg k y) (T.sectionAt u) := by
  let _ : (record h hr).m.NeBot := (inferInstance : (atTop:Filter (PanelGate D.swell)).NeBot)
  exact hw.axis (hr.axis_step hr') hp.section_near he

end Folio
end Hilbert16.Insertion.StateGraph
