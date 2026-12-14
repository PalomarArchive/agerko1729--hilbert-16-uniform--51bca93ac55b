module

public import Hilbert16.Flags.AxisFilter
public import Hilbert16.Flags.AxisGeometry

@[expose] public section

/-! At zero the real independent pilot lands exactly on
the exposed projection of the given chart. -/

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

local notation "σ" => RealProfile.axisFilter L bg g y

namespace AxisGeometry
variable (C : P.Columns B.Y) (hc : C.prj (Complexify.lift y) = incline B.Y B.b)
    {a : B.X × B.Y→α} (ha : Tendsto a B.blurred l)
    (hs : ∀ᶠ x in B.blurred,L.jointPoint bg (a x) (0,g (a x) (0,C.window y (incline B.Y x.2)))=view x)
include hc ha hs

theorem sampled : Tendsto view B.blurred σ := by
  let w (x : Z) := C.window y (incline B.Y x.2)
  let q (x : Z) := ((a x,(0:ℝ)),retract (w x))
  have ht : Tendsto w B.blurred (𝓝 (Complexify.lift y)) := by
    have hw := (C.window_analytic y a₀).continuousAt.tendsto
    rw [show C.window y a₀ = Complexify.lift y by rw [←hc,C.window_center]] at hw
    exact hw.comp (((incline B.Y).continuous.tendsto _).comp tendsto_snd)
  have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  have hq : Tendsto q B.blurred (RealProfile.moving l 0 ×ˢ 𝓝 y) :=
    (ha.prodMk (tendsto_principal.mpr (.of_forall fun _ => by simp))).prodMk (hr.continuousAt.tendsto.comp ht)
  refine ((RealProfile.axis_moves L bg g y 0).comp hq).congr' ?_
  filter_upwards [hs] with x hx
  change L.jointPoint bg (a x) (0,g (a x) (0,Complexify.lift (retract (w x))))=view x
  rw [show Complexify.lift (retract (w x))=w x from C.window_real y x.2]
  exact hx

theorem of_samples (hv : ∀ᶠ x in B.blurred,AnalyticAt ℝ view x)
    (h₀ : ∀ᶠ x in B.blurred,(view x).1 0=(G.W.Z (Fin.last D.n) x:ℂ))
    (hz : ∀ᶠ x in B.nearby,∀ i,(view x).1 i=(G.W.Z i.rev x:ℂ)) :
    G.AxisGeometry L bg y P g C view σ :=
  ⟨hc,hv,sampled C hc ha hs,RealProfile.axis_moves L bg g y,h₀,hz,_,ha,hs⟩

end AxisGeometry
end Hilbert16.Insertion.StateGraph
