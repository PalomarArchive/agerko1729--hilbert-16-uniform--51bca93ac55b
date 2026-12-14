module

public import Hilbert16.Flags.Variations.ChordMid
public import Hilbert16.Flags.Variations.ChordEdge
public import Hilbert16.Flags.Variations.ViewsRefine

@[expose] public section

/-! Paired sweeps at a registered edge give an admissible
trial segment on its lower side. -/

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
  [l.NeBot] (hc : L.FreezeContext M y bg)
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "u" => (P.chordBefore L bg i v F j)
local notation "w" => (P.chordAfter L bg i v F j)
local notation "m₀" => (map (insertChord 0 Δ) (zone j.l))
local notation "m₁" => (map (insertChord (-Δ) Δ) (zone j.l))
local notation "V" => (re ∘ j.phase ∘ Prod.fst)
local notation "T" => (P.motion L bg v)
variable (hl : R.Linked) (ho : R.Watches hc) (hi : i ≠ 0)
include hc hl ho hi

omit ho hc [l.NeBot] in
lemma ChordBound.restricted (hb : P.ChordBound L bg i v F j)
    (he : P.chordEdge L bg i v F j hb ∈ R.restrictions.edge i.val) :
    ∃ C,∀ᶠ x in zone j.l,|height i (w x)-(j.phase x.1).re| ≤ C := by
  have hp := (Register.restricted_match hl he).2 hi
  have ht : Tendsto (fun x => coord i (w x)-coord i (u x)) (zone j.l) (𝓝 0) := hp.close i le_rfl
  obtain ⟨c,h⟩ := hb
  refine ⟨1+c,?_⟩
  filter_upwards [h,ht.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx hh
  have ha : |height i (w x)-height i (u x)| ≤ 1 := (abs_re_le_norm _).trans hh
  exact (abs_sub_le _ _ _).trans (add_le_add ha hx)

theorem ChordTest.registered (hr : (T).Regular L bg R J) (hs : P.Safety R)
    (h0 : (fun x => γ x 0) =ᶠ[j.l] j.after) (hγ : P.Captured L bg (prev i) v j.after m₀)
    (hb : P.ChordBound L bg i v F j)
    (he : P.chordEdge L bg i v F j hb ∈ R.restrictions.edge i.val)
    (E : (T).Derivative L bg D R J) (ht : R.Limits E.tree (E.tree.centerValue (lift y))) :
    P.ChordTest R J v D F i j := by
  have ha := hb.restricted hl hi he
  obtain ⟨k,hk,hrk⟩ := he
  exact ChordTest.projected hc hl ho hi hr hs h0 hγ hk hrk.after ha E ht

end Profile
end Hilbert16.Flags.Layout
