module

public import Hilbert16.Flags.Segment.Aggregate
public import Hilbert16.Flags.Segment.Interpolate
public import Hilbert16.Flags.Segment.Rows

@[expose] public section

/-! At a receding collar or side, differentiation preserves
the asymptotic transition and the order of each piece. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
local notation "ℬ" => L.sampleBorder y bg i side

variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs

variable {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
  {P : L.TargetFamily m B (Y:=ι → ℂ)} {Q : β → Gaussian.Request ι d}

theorem TargetFamily.TargetJets.sense_edges (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (v : ι → ℂ) (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    (he : Support.Transitions ℬ (height i) D.root D.support (sidePiece i D)) :
    Support.Transitions (P.border p i side) (height i ∘ P.point)
      (sense L bg (0,v) D.root ∘ P.point) D.support (fun t => sense L bg (0,v) (sidePiece i D t) ∘ P.point) ∧
    (∀ t ∈ D.support.set,Rate (P.border p i side) (height i ∘ P.point) t
      (sense L bg (0,v) (sidePiece i D t) ∘ P.point)) := by
  obtain ⟨hw,ht',hw'⟩ := h.lens v ht
  obtain ⟨⟨b,hb⟩,hs'⟩ := hw.along_rows ht' hg hs hp
    (hw'.filter_mono ((P.lens bg v d).border_le p i side)) hi hJ hD hf hk 2
  exact h.differentiate ht hg hs hp hb hs' he

theorem sense_transition (v : ι → ℂ) (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    (he : Support.Transitions ℬ (height i) D.root D.support (sidePiece i D)) :
    Support.Transitions ℬ (height i) (sense L bg (0,v) D.root) D.support
      (fun t => sense L bg (0,v) (sidePiece i D t)) ∧
    Support.Orders ℬ (height i) D.support (fun t => sense L bg (0,v) (sidePiece i D t)) := by
  constructor
  · apply AllEdges.aggregate hg hs
    intro β m _ d B C p P Q h ht hp
    exact (h.sense_edges hg hs ht hp v hi hJ hD hf hk he).1
  intro t ht c hc
  refine ⟨0,?_⟩
  intro β m _ d B C p P Q h hu hp
  filter_upwards [(h.sense_edges hg hs hu hp v hi hJ hD hf hk he).2 t ht c hc] with w hw
  simpa only [mem_ofPred_eq,comp_apply,zero_sub,neg_mul] using hw

end Hilbert16.Flags.Layout
