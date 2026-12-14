module

public import Hilbert16.Flags.RecordAvailable
public import Hilbert16.Flags.Intrinsic.Slope
public import Hilbert16.Flags.RecordPivot
public import Hilbert16.Flags.Intrinsic.RecordTransfer
public import Hilbert16.Flags.Intrinsic.NextGeometry

@[expose] public section

/-! Recovering a simple vertical equation from a real
pivot on the measured axis. -/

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
local notation "v" => C.vertical
namespace Folio
variable (h : H.AxisGeometry D.wide bg y P g C view (RealProfile.axisFilter D.wide bg g y))
    (hr : RealProfile.Readiness D.wide bg y P g M)
local notation "R" => record h hr
local notation "S" => axisRing R σ
include h hr

theorem record_signal (hp : G.RealPivot T H f u) (hb : (R).AxisBasics σ) (hf : f ∈ (S).full) :
    ∃ A : Tree D.n (ι→ℂ) (D.n+1),∃ c : ℝ,hr.Available A ∧
      (A.root ∘ view =ᶠ[(T.box B).nearby] Complex.ofReal ∘ f) ∧ RealProfile.RegularSignal L bg y P g v A c := by
  have hg : H.Reports S := record_reports h hr
  have ho : (S).Ordinary := hb.ordinary
  obtain ⟨q,_,hq⟩ := (Reports.differentiated hg (fun _ ha => Box.GermRing.Ordinary.full ho ha) hf).bounded (Box.bounded_of_limit hp.base)
  let _ : (T.box B).ranges.NeBot := (T.box B).hits.neBot
  have hz := tendsto_nhds_unique hq.values hp.base
  obtain ⟨c,hc,hs⟩ := hp.simple
  let d : (T.box B).Y := (0,1)
  have ht : Tendsto (Scales.diff f (0,d)) (T.box B).ranges (𝓝 (axial q 1 d (T.box B).b)) :=
    (hq.jets 1 d).congr' (hq.analytic.mono fun _ hw => Scales.jet_one_eq_diff hw.differentiableAt _)
  have he := tendsto_nhds_unique ht hs
  obtain ⟨A,hA,h',hv⟩ := record_pivot h hr rfl d (Box.GermRing.mem hf) hq hz (he.symm ▸ hc)
  exact ⟨A,_,record_available h hr hA,h',hv⟩

end Folio
end Hilbert16.Insertion.StateGraph
