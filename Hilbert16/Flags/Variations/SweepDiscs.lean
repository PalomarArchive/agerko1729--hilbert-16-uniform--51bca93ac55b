module

public import Hilbert16.Flags.Variations.Sweep

@[expose] public section

/-! Moving both ends of a junction in the same ordinary
direction gives the transitions needed for differentiation. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {j k : Junction n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R : L.Register bg y} {J : Set (ι→ℂ)}
  {e : Filter (j.ι × ℂ)}
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "V" => (re ∘ j.phase ∘ Prod.fst)
local notation "T" => (P.motion L bg v)

theorem Sweep.crosses (h : P.Sweep R i v j e) {D : Tree n Y (i.val+1)}
    (hd : R.panel.Fits J D) :
    ∀ᶠ a in atTop,
      let x := fun t => 𝒢 t (shortStep j.phase a t)
      let z := fun t => Γ t (shortStep j.phase a t)
      Tree.Crossing x z (heightRow i ∘ x) j.l D := by
  let s := P.sweepEdge L bg i v j e h.bound
  obtain ⟨k,hk,hr⟩ := h.edge
  have ht : s.crosses D := hr.crosses (hd.checked.2.1 k hk)
  filter_upwards [h.reaches.select] with a ha
  let π := fun x => (x,shortStep j.phase a x)
  let p : Junction n Y := ⟨_,j.l,s.phase ∘ π,s.large.comp ha,s.before ∘ π,s.after ∘ π⟩
  have hu : p.Refines s := fun _ hh => ha.eventually hh
  exact hu.crosses ht

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hl : R.Linked) (ho : R.Watches hc)
  (hp : P.valid L bg R J) (hs : P.Safety R) (ht : P.OrdinaryReady (lift y)) (hy : lift y ∈ J)
include hc hl ho hp hs ht hy

theorem Sweep.twoDiscs (hj : j ∈ R.edge i.val) (h : P.Sweep R i v j e) :
    Nonempty (R.panel.TwoDiscs J i.val ((T).sense L bg) j ((T).chargeSpeed L bg i.isLt)) := by
  have hg := hl i j hj
  obtain ⟨s,hb⟩ := hg.2
  obtain ⟨H,hH⟩ := hc.border_active (.inl rfl) hb.le
  refine ⟨(hp.2 v).twoDiscs hp.1 i.isLt hj (c:=0) (d:=0) (h.actions hc hl ho hp hs)
    (h.trial hc hl ho hp hs ht hy) h.starts h.starts' hg.1.1.symm (hH.exacts.and hH.late)
    (h.reaches.and h.reaches) ?_⟩
  intro D hD
  simp only [Pi.zero_apply,zero_add]
  exact h.crosses hD

theorem differentiate_sweeps (h : ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,∃ e,P.Sweep R i v j e)
    {q : ℕ} (hq : q ≤ n+1) : R.panel.Differentiates J ((T).sense L bg) (T).atTip q := by
  refine (hp.2 v).differentiate_discs hp.1 hq fun s hs' j hj => ?_
  obtain ⟨e,he⟩ := h (top hs') j hj
  exact he.twoDiscs hc hl ho hp hs ht hy hj

end Profile
end Hilbert16.Flags.Layout
