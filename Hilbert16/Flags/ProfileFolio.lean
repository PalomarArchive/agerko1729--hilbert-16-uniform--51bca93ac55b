module

public import Hilbert16.Flags.ProfileBounds
public import Hilbert16.Flags.Intrinsic.FolioTests
public import Hilbert16.Flags.SystemOrder

@[expose] public section

/-! For clean records the tightening of the test sets is a
consequence of the controls already needed for analytic composition. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  {P : G.Folio ι} {U : Tree D.n (ι→ℂ) (D.n+1)} {O : Set (ComplexSpace B.Y)} {J : Set (ι→ℂ)}
  {R : Profile D.n ι} {v : ι→ℂ} {C : D.wide.Register P.bg P.y}
local notation "b" => incline B.Y B.b


theorem Controls.tightens (h : P.Controls) (he : P.center = Complexify.lift P.y)
    (ho : O ∈ 𝓝 b) (hj : P.ρ '' O ⊆ J)
    (hc : ∀ᶠ t in P.m,(P.regs t).Refines C) :
    Profile.Tightens C J P.m P.regs := by
  refine ⟨hc,fun U hU hC S hS => ?_⟩
  have hf := hU.legal.restrict hj
  have hh : P.Fits U := ⟨⟨O,ho,hf⟩,hc.mono fun _ h => h.checked hU.checked⟩
  obtain ⟨d,hd⟩ := hC.first_zero hf
  rw [← he] at hS
  exact (h hh ho hd.cleared S hS).mono fun _ h => h.2.2

theorem Controls.checks (h : P.Controls) (he : P.center = Complexify.lift P.y)
    (ho : O ∈ 𝓝 b) (hj : P.ρ '' O ⊆ J) (hc : ∀ᶠ t in P.m,(P.regs t).Refines C)
    (hr : R.Record C J)
    (hd : C.panel.Differentiates J ((R.motion D.wide P.bg v).sense D.wide P.bg) (R.motion D.wide P.bg v).atTip (D.n+1))
    (ht : C.panel.Fits J U) (hu : U.Clean) (hv : (R.motion D.wide P.bg v).partialTip U (Complexify.lift P.y) ≠ 0) :
    ∀ᶠ t in P.m,R.Checks (P.regs t) v U :=
  hr.checks (h.tightens he ho hj hc) hd ht hu hv

end Hilbert16.Insertion.StateGraph.Folio
