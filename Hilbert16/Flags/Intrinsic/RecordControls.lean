module

public import Hilbert16.Flags.AxisResult
public import Hilbert16.Flags.Variations.ObservedLimit
public import Hilbert16.Flags.Intrinsic.ProfileLimits

@[expose] public section

/-! Restriction to the terminal ordinary graph suffices for
control of all central transition and active samples. -/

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


local notation "F₀" => record h hr

lemma record_cut (hv : (F₀).Fits V) (ho : O ∈ 𝓝 a₀) (hc : V.Cleared J 0) :
    ∃ t : PanelGate D.swell,∃ K : Set Y,b ⁻¹' K ∈ 𝓝 (Complexify.lift y) ∧ V.Cleared K 0 ∧
      ((G₀).register t).panel.Fits K V ∧ AnalyticAt ℂ V.centerValue (Complexify.lift y) := by
  obtain ⟨E,hE,hV⟩ := hv.legal
  change V.Legal (ρ '' E) at hV
  obtain ⟨t,ht⟩ := record_checked h hr hv
  let K := ρ '' (E ∩ O)
  have hk : b ⁻¹' K ∈ 𝓝 (Complexify.lift y) := C.domain hr.ready (h.center.symm ▸ inter_mem hE ho)
  have hm : V.Legal K := hV.restrict (image_mono inter_subset_left)
  have hh : Complexify.lift y ∈ K := (hr.ready.value («L»:=L) (bg:=bg)) ▸
    (show b (Complexify.lift y) ∈ K from mem_of_mem_nhds (s:=b ⁻¹' K) hk)
  refine ⟨t,K,hk,hc.mono (image_mono inter_subset_right),⟨hm,ht⟩,?_⟩
  rw [Tree.center_array]
  exact hm.analytic_array _ _ hh

theorem record_controls : (F₀).Controls := by
  intro V O hv ho hc S hS
  obtain ⟨t,K,hk,hc,hf,ha⟩ := record_cut h hr hv ho hc
  rw [record_center] at hS
  have hJ := C.domain («L»:=L) (bg:=bg) hr.ready (h.center.symm ▸ ho)
  change ∀ᶠ z : PanelGate D.swell in atTop,(((G₀).register z).observed hr.context).EndsIn _ ∧
    (((G₀).register z).observed hr.context).Excludes V ∧ (((G₀).register z).observed hr.context).Inside S V
  filter_upwards [hr.limits hc hk ha.continuousAt hf,eventually_ge_atTop t] with z hz ht
  have hw := Register.Limits.observed hr.context hz (((G₀).fewer ht).fits hf)
  exact ⟨hr.ends z hJ,hw.excludes le_rfl,hw.inside le_rfl hS⟩

theorem record_axis_limit (hv : (F₀).OnAxis (RealProfile.axisFilter L bg g y) V)
    (ho : O ∈ 𝓝 a₀) (hc : V.Cleared J 0) :
    Tendsto V.root (RealProfile.axisFilter L bg g y) (𝓝 (V.centerValue (F₀).center)) := by
  obtain ⟨t,K,hk,hc,hf,ha⟩ := record_cut h hr hv.1 ho hc
  rw [record_center]
  exact hr.real_limit hc hk ha hf hv.2

theorem record_axisTests (hs : s = RealProfile.axisFilter L bg g y) : (F₀).AxisTests s := by
  subst s
  exact ⟨fun hv he => record_real h hr hv he,fun hv ho hc =>
    ⟨record_axis_limit h hr hv ho hc,record_controls h hr hv.1 ho hc⟩⟩

end Folio
end Hilbert16.Insertion.StateGraph
