module

public import Hilbert16.Flags.AxisResult
public import Hilbert16.Flags.AxisLimitSlope
public import Hilbert16.Flags.AxisTipSlope

@[expose] public section

/-! Comparison of the formal pivot with the first ordinary
jet of a real representative. -/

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

theorem record_slope (hh : (F').OnAxis s V) (hc : V.Clean)
    (he : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) (hl : B.Limits f q) (d : B.Y) :
    (P.motion L bg (C.inc (incline B.Y d))).partialTip V x₀ = (axial q 1 d B.b:ℂ) := by
  obtain ⟨O,ho⟩ := record_real h hr hh he
  have hz := ho.slope (RealProfile.clean_cleared hc ho.radial.legal) hl d
  have hb : x₀ ∈ (F').ρ '' O := by
    rw [←record_center h hr];exact mem_image_of_mem _ (mem_of_mem_nhds ho.radial.near)
  have ha : AnalyticAt ℂ V.centerValue x₀ := by
    rw [Tree.center_array];exact ho.radial.legal.analytic_array _ _ hb
  exact (C.ordinary_slope hr.ready h.center ha d).unique hz

omit h hr in
theorem axial_regular {A : B.Axis} (hl : B.Limits f q) (ho : A.Order q 1) :
    q B.b=0 ∧ axial q 1 (A.e (0,1)) B.b≠0 := by
  have hv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (A.analytic_profile hl.ordinary)).mp ho
  have ha : A.read (A.b,A.t)=B.b := A.read_coords _
  have he := hv.1 0 one_pos
  simp only [iteratedDeriv_zero,Box.Axis.profile,ha] at he
  refine ⟨he,?_⟩
  rw [←ha,A.axial_vertical]
  exact hv.2

end Folio
end Hilbert16.Insertion.StateGraph
