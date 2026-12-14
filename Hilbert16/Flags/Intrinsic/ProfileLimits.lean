module

public import Hilbert16.Flags.Intrinsic.ForwardLimits
public import Hilbert16.Flags.Intrinsic.RealAxisLimit

@[expose] public section

/-! All central branches of a cleared tree approach the same
terminal value in the tests of a sufficiently late gate. -/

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
local notation "Q" => Outward.together (GateRegister.samples G t) (GateRegister.individuals G t) (GateTriple.groups R t)
attribute [local irreducible] Moving.MasterTrial Moving.Tracks Moving.Similar

include h
theorem Readiness.limits (hc : D.Cleared J 0) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) (hf : ((R).register t).panel.Fits J D) :
    ∀ᶠ u in atTop,((R).register u).Limits D c := by
  have ho (B U : ℝ) (hu : 2 ≤ U) : ∀ᶠ A in atTop,∃ V ∈ l,OutTests Q D A B U V :=
    Outward.common_decay h.context hu hf le_rfl B
  let w : PanelGate l := {t with predictor := fun A B U => t.predictor A B U+2*D.trimCost}
  filter_upwards [h.moving_limits hc hj hh hf,PanelGate.gate_with_anchors ho,eventually_ge_atTop t,
    eventually_ge_atTop w] with u hs he hu hw
  refine Outward.triple_limits hc ?_ ?_ hs (fun _ ⟨k,hk,_⟩ => Generates.ends hk hj)
    (fun _ ⟨k,hk,_⟩ => Generates.limit hk h.ready hh)
  · intro F hF
    have ht := (G).individuals_anti hu hF
    obtain ⟨d,k,_,hg,ha⟩ := hF
    obtain ⟨V,_,hv,ht'⟩ := he _ _ _ F.hU hg.1
    exact h.fixed_complete hj hh hf ht (hv ha) ht'
  rintro _ ⟨F,d,k,v,hF,hg,ha,hv,rfl⟩
  obtain ⟨V,_,hz,ht⟩ := he _ _ _ F.hU hg.1
  exact h.batch_limited hj hh hf hF (hg.weaken hu) (hu.2.2.2 _ _ _ ha) le_rfl
      ((hw.2.1 _ _ _).trans hv) hc (hz ha) ht

theorem Readiness.controls (hc : D.Cleared J 0) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hf : ((R).register t).panel.Fits J D)
    (hu : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) :
    Tendsto D.root (axisFilter L bg g y) (𝓝 c) ∧ ∀ S ∈ 𝓝 c,∀ᶠ u in atTop,
      ((R).register u).EndsIn J ∧ ((R).register u).Excludes D ∧ ((R).register u).Inside S D := by
  have hx : lift y ∈ J := (h.ready.value (L:=L) (bg:=bg)) ▸ (show b (lift y) ∈ J from mem_of_mem_nhds (s:=b ⁻¹' J) hj)
  have hh : AnalyticAt ℂ D.centerValue (lift y) := by
    rw [Tree.center_array]
    exact hf.legal.analytic_array _ _ hx
  refine ⟨h.real_limit hc hj hh hf hu,fun S hS => ?_⟩
  filter_upwards [h.limits hc hj hh.continuousAt hf] with u hU
  exact ⟨h.ends u hj,hU.excludes le_rfl,hU.inside le_rfl hS⟩

end Hilbert16.Flags.RealProfile
