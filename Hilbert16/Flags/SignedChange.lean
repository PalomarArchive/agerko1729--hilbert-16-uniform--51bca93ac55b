module

public import Hilbert16.Flags.Presented

@[expose] public section

/-! Changing the analytic ordinary chart of a signed presentation.
Only the components linked to dependent scales must agree. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {J K : Set Y} {y : Y}

variable [NormedSpace ℝ Y] {D : Tree n Y (n+1)}

def LocalSigned (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) :=
  ∃ J ∈ 𝓝 y, L.Development bg J D

lemma LocalResolved.signed (h : L.LocalResolved bg y D) : L.LocalSigned bg y D :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.signed⟩

lemma LocalSigned.change (hd : L.LocalSigned bg y D) (he : ∀ᶠ u in 𝓝 y, ∀ i, L.dep i → bg i u = bh i u) :
    L.LocalSigned bh y D := by
  obtain ⟨J,hj,hd⟩ := hd
  exact ⟨_,inter_mem hj he,(hd.restrict inter_subset_left).change (fun _ hx => hx.2)⟩

lemma LocalResolved.change (hd : L.LocalResolved bg y D) (he : ∀ᶠ u in 𝓝 y, ∀ i, L.dep i → bg i u = bh i u) :
    L.LocalResolved bh y D := by
  obtain ⟨J,hj,hh⟩ := hd.signed.change he
  exact ⟨J,hj,hh,hd.clean⟩

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {g : X → Y} {x : X}

theorem LocalSigned.mapOrd (h : L.LocalSigned bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalSigned (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩

end Hilbert16.Flags.Layout
