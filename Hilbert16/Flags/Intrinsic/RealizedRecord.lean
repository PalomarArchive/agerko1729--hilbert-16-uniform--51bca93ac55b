module

public import Hilbert16.Flags.Intrinsic.AffineRecord
public import Hilbert16.Flags.Intrinsic.FirstArchive

@[expose] public section

/-! A finite triangular presentation of a physical ring,
up to agreement of the physical view on the real germ. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
    {R : G.Folio ι} {s : Filter (Point D.n (ι→ℂ))}
local notation "Y" => (ι→ℂ)
local notation "L" => D.wide

def Realized (R : G.Folio ι) (s : Filter (Point D.n Y)) :=
  ∃ (bg : Fin (D.n+1) → Y → ℂ) (y : ι→ℝ) (P : Profile D.n ι) (C : P.Columns B.Y)
    (M : ℝ) (g : α → ℂ × Y → Y) (w k : B.X × B.Y → Point D.n Y)
    (h : G.AxisGeometry L bg y P g C w (RealProfile.axisFilter L bg g y))
    (hr : RealProfile.Readiness L bg y P g M),
    hr.Saved ∧ s=RealProfile.axisFilter L bg g y ∧ w =ᶠ[B.nearby] k ∧ R=(record h hr).repoint k

theorem Realized.tests (h : R.Realized s) : R.AxisTests s := by
  obtain ⟨_,_,_,_,_,_,w,k,h,hr,_,rfl,hw,rfl⟩ := h
  exact (record h hr).repoint_tests _ hw (record_axisTests h hr rfl)

theorem Realized.start (h : G.AffineState) :
    ∃ bg,∃ C : Collection (D:=D) bg,∃ s ≤ (L).interiorFilter bg (incline B.Y B.b),
      G.Linked bg ∧ (Folio.start G bg C).Realized s := by
  obtain ⟨bg,hg,hs,M,V,h₀,hr⟩ := affine_start h
  exact ⟨bg,firstCollection hr.context,_,hs,hg,bg,_,_,_,M,_,_,_,h₀,hr,hr.saved_empty,rfl,V.view_eq,first_record h₀ hr⟩

end Hilbert16.Insertion.StateGraph.Folio
