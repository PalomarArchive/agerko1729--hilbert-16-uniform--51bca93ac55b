module

public import Hilbert16.Flags.AxisGeometry
public import Hilbert16.Flags.PilotTravel

@[expose] public section

/-! Real directions in the smaller graph pull back through
the exposed slots of the triangular system. -/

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

omit [l.NeBot] hv in
lemma domain : b ⁻¹' J ∈ 𝓝 (Complexify.lift y) := by
  rw [←h.center] at ho
  exact C.domain hr.ready ho

theorem radial_tests (hc : IsPreconnected O) (ha : AnalyticOnNhd ℂ ρ O) :
    RadialTests ρ O V := by
  refine ⟨ho,hc,ha,fun w => ?_⟩
  have hφ := RealProfile.Pilot.radial_line L C h.center w
  obtain ⟨A,B',U,R,T,W,X,ht,ha,hd,he,hx,_⟩ := hr.travel hv (h.domain hr ho) tendsto_id hφ 0
  let S : Survey (D:=D) l J V := ⟨l,inferInstance,L,A,R,U,2,some 0,T,W,X,ht⟩
  refine ⟨α,l,inferInstance,S,?_⟩
  change ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2=ρ (radial B.b w (T.Z 0 x)⁻¹)
  rw [hx]
  filter_upwards [(T.anchor _ _).eventually ha] with x ha
  have he : L.inverseLeast x.1 x.2=(T.Z 0 x)⁻¹ := by
    change _ = (Complex.exp (L.path (T.a x.1) (T.b x.1) 0 x.2))⁻¹
    rw [show T.a x.1=x.1 from ha,L.inverseLeast_eq x.1 (T.b x.1)]
  exact congrArg (fun u => ρ (radial B.b w u)) he

end AxisGeometry
end Hilbert16.Insertion.StateGraph

