module

public import Hilbert16.Flags.Variations.TwoDiscs
public import Hilbert16.Flags.Variations.Height
public import Hilbert16.Flags.SlopeRate
public import Hilbert16.Flags.RegisterSpeed

@[expose] public section

/-! The phase derivative along the solved ordinary direction
is precisely the charge velocity in the coefficient tree. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Implicit Transfer Complexify Response TrialSegment
open scoped Classical
variable {α ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n q : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {y : ι → ℝ} {C : L.Register bg y} {J : Set (ι → ℂ)} {T : GraphTangent n ι}
    {p : Junction n (ι → ℂ)} {l : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n (ι → ℂ)}
    {place : p.ι × ℂ → ℂ} {H : Site L i (uncurry γ) place l} {F : Point n (ι → ℂ) → ℂ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "W" => p.phase ∘ Prod.fst

namespace GraphTangent

theorem chargeSpeed_eq (T : GraphTangent n ι) (hq : q+1 ≤ n+1) {a : X}
    (ha : L.Balanced bg a) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) a.2) :
    T.sense L bg (q+1) (heightRow (top hq)) a = T.chargeSpeed L bg hq a := by
  simp only [GraphTangent.sense,chargeSpeed,Finset.sum_apply,Pi.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [height_sense _ ha hg,L.velocityTree_read bg _ hq (top hq) (Nat.le_succ q) ha]

variable {l' : Filter (p.ι × ℂ)} {γ' : p.ι → ℂ → Point n (ι → ℂ)}
    {c d : p.ι → ℂ}

def Regular.twoDiscs (h : T.Regular L bg C J) (hc : Charged L bg C J)
    (hq : q+1 ≤ n+1) (hp : p ∈ C.edge q)
    (hu : DiscActions l p.phase γ (T.sense L bg (q+1)) (C.panel.fields (q+1)))
    (hl : C.panel.DiscTrial J q (T.sense L bg) p l' γ')
    (ha : (fun x => γ x (c x)) =ᶠ[p.l] p.before) (hb : (fun x => γ' x (d x)) =ᶠ[p.l] p.after)
    (hh : heightRow (top hq) ∘ p.before =ᶠ[p.l] p.phase)
    (hg : ∀ᶠ x in p.l,L.Balanced bg (p.before x) ∧ ∀ j,L.dep j → AnalyticAt ℂ (bg j) (p.before x).2)
    (hr : ∀ᶠ a in atTop,Tendsto (insertChord c (shortStep p.phase a)) (zone p.l) l ∧
      Tendsto (insertChord d (shortStep p.phase a)) (zone p.l) l')
    (hx : ∀ D : Tree n Y (q+1),C.panel.Fits J D → ∀ᶠ a in atTop,
      let x := fun t => γ t (c t+shortStep p.phase a t)
      let z := fun t => γ' t (d t+shortStep p.phase a t)
      Tree.Crossing x z (heightRow (top hq) ∘ x) p.l D) :
    C.panel.TwoDiscs J q (T.sense L bg) p (T.chargeSpeed L bg hq) where
  upper := γ
  lower := γ'
  top := l
  bottom := l'
  c := c
  d := d
  start := ha
  start' := hb
  parent := hu
  child := hl
  height := heightRow (Layout.top hq)
  ok := C.height_field (Layout.top hq)
  original := hh
  slope := hg.mono fun _ h => T.chargeSpeed_eq hq h.1 h.2
  slow := Panels.uncharged_slow hp (h.speed hc hq)
  reaches := hr
  crosses := hx

theorem Regular.differentiate_discs (h : T.Regular L bg C J) (hc : Charged L bg C J) (hq : q ≤ n+1)
    (hd : ∀ s (hs : s+1 ≤ n+1),∀ p ∈ C.edge s,
      Nonempty (C.panel.TwoDiscs J s (T.sense L bg) p (T.chargeSpeed L bg hs))) :
    C.panel.Differentiates J (T.sense L bg) T.atTip q := by
  apply h.differentiate hc hq
  intro s hs E he p hp D hD
  exact (hd s hs p hp).some.perturbs he hD

end GraphTangent
end Hilbert16.Flags.Layout

