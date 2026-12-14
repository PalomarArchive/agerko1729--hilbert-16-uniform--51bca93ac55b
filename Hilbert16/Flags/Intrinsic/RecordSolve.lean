module

public import Hilbert16.Flags.Intrinsic.RecordSignal
public import Hilbert16.Flags.Intrinsic.RealizedRecord
public import Hilbert16.Flags.Intrinsic.Transitions

@[expose] public section

/-! A regular scalar restriction preserves the triangular
presentation if the complex profiles admit transitions. -/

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
namespace Folio
variable (h : H.AxisGeometry D.wide bg y P g C view (RealProfile.axisFilter D.wide bg g y))
    (hr : RealProfile.Readiness D.wide bg y P g M)
local notation "R" => record h hr
local notation "S" => axisRing R σ
include h hr

variable (a : RealProfile.Transitions) (hp : G.RealPivot T H f u)
include a hp

theorem record_solve (hs : hr.Saved) (hb : (R).AxisBasics σ) (hf : f ∈ (S).full) :
    ∃ W : G.Folio ι,∃ t,W.Realized t ∧ (R).AxisPulls σ W t (T.sectionAt u) := by
  obtain ⟨A,c,hA,he,hv⟩ := record_signal h hr hp hb hf
  obtain ⟨Z⟩ := hp.restored (record_reports h hr) hf
  obtain ⟨hu,hr',hS,hT⟩ := a.step hr hs hA hv (C.extend_offset A)
  have h' := h.step Z hp hu (h.zero_restored Z hv.axial he)
  have ht : (R).Transfers (record h' hr') := record_transfers h hr h' hr' fun _ ho =>
    hT _ (C.domain hr.ready (h.center.symm ▸ ho))
  exact ⟨record h' hr',_,⟨bg,y,_,_,M,_,_,_,h',hr',hS,rfl,.rfl,rfl⟩,
    record_pulls h hr h' hr' hp (Z.section_agrees.fun_comp view) ht⟩

end Folio
end Hilbert16.Insertion.StateGraph

namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Elimination Transfer
variable {α ι : Type} [Fintype ι] {D : System α} {B : Box} {T : Parameter}
  {G : StateGraph D B} {H : StateGraph D (T.box B)} {f : (T.box B).Scalar} {u : B.Scalar}
  {P : H.Folio ι} {s : Filter (Point D.n (ι→ℂ))}

theorem Realized.solve (a : RealProfile.Transitions) (hp : G.RealPivot T H f u)
    (h : P.Realized s) (hb : P.AxisBasics s) (hf : f ∈ (P.axisRing s).full) :
    ∃ W : G.Folio ι,∃ t,W.Realized t ∧ P.AxisPulls s W t (T.sectionAt u) := by
  obtain ⟨bg,y,Q,C,M,g,w,k,h,hr,hS,rfl,hw,rfl⟩ := h
  let σ := RealProfile.axisFilter D.wide bg g y
  have he := (record h hr).repoint_ring σ hw
  have hB : (record h hr).AxisBasics σ := ⟨fun hg => he ▸ hb.ordinary hg,fun z => he ▸ hb.power z⟩
  obtain ⟨W,t,hW,ht⟩ := record_solve h hr a hp hS hB (he ▸ hf)
  exact ⟨W,t,hW,fun _ hu => ht _ (he ▸ hu)⟩

end Hilbert16.Insertion.StateGraph.Folio
