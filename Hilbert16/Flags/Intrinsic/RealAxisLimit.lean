module

public import Hilbert16.Flags.Intrinsic.ProfileAxis
public import Hilbert16.Flags.Intrinsic.VoyageLimits
public import Hilbert16.Flags.SeamReadiness
public import Hilbert16.Flags.AxisAnalytic

@[expose] public section

/-! Real-axis estimates are obtained by sampling analytic
ordinary arcs at every finite backstep. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
local notation "c" => D.centerValue (lift y)
local notation "F" => field L bg g D
include h

theorem Readiness.real_limit (hc : D.Cleared J 0) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hh : AnalyticAt ℂ D.centerValue (lift y)) (hf : ((R).register t).panel.Fits J D)
    (hu : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) :
    Tendsto D.root (axisFilter L bg g y) (𝓝 c) := by
  have hr := ((R).pair t).fits hf
  have hv := (h.packet.adequate t).opens
  have hp : AnalyticAt ℂ (D.centerValue ∘ b) (lift y) := hh.comp_of_eq h.ready.analytic h.ready.value
  unfold axisFilter
  refine tendsto_iSup.mpr fun B => tendsto_map'_iff.mpr ?_
  have hx : Tendsto (axisPoint L bg g) (moving l B ×ˢ 𝓝 y) (axisFilter L bg g y) := le_iSup (fun B : ℝ =>
    map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)) B
  have ha := (h.carrier B).charts.analytic (h.hol hx hu)
  have ht : ∀ N : ℕ,∃ d ≥ N,Traces L B y F (D.centerValue ∘ b) d := by
    intro N
    obtain ⟨R₀,hR,U,q,hU,hq,he,hw⟩ := hv (back B D)
    obtain ⟨A,⟨M',B',p,r,k,n',hB,hp',ht⟩,hw⟩ := (hw.and_eventually (EdgeTest.eventually h.context hU hr R₀)).exists
    exact ⟨N,le_rfl,ht.test (h.carrier B') h.ready.analytic hj hB hq he hp' hr hc hR hw (.of_forall fun _ => .rfl) N⟩
  have hs := Observes.value (Traces.measured ht ha hp 0).both.1
  rw [comp_apply,h.ready.value] at hs
  exact hs

end Hilbert16.Flags.RealProfile
