module

public import Hilbert16.Flags.Variations.Source
public import Hilbert16.Flags.Intrinsic.RawFlank

@[expose] public section

/-! Fixed forward rays and moving samples admit a common
description using the independent targets. -/

noncomputable section
open Function Filter Set Topology 
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {M A B U p : ℝ} {d k r : ℕ} {P : Profile n ι} {W : Set α} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "b" => (P.ordinary L bg)
attribute [local irreducible] sampleBorder Moving.points
variable [l.NeBot] (ho : P.OrdinaryReady (lift y))

variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {π : β→ι→ℂ} {φ : β→ℂ→ι→ℂ}
omit [l.NeBot] in
lemma pilot_change (ho : P.OrdinaryReady (lift y)) (h : P.Landing bg y T φ k)
    (ha : Tendsto π m (𝓝 (lift y))) (hb : ∀ᶠ x in m,T.ord x-π x ∈ P.offsets) :
    b ∘ π =ᶠ[m] b ∘ T.ord := by
  obtain ⟨_,ht⟩ := h.seed.recedes
  exact ho.agree_class ha ht.target_limit hb

variable {F : SampleSet L bg y} {s : Filter (F.β × ℂ)}
include ho
theorem DeckArrival.source (h : DeckArrival F P b k) (hw : W ∈ l)
    (hs : ∀ η>0,s ≤ F.D.overlap bg F.B i F.A F.p η)
    (hl : Tendsto (height i ∘ F.D.raw bg i) s atTop) :
    P.Source L bg y F.A F.B F.p k W i (F.D.raw bg i) (F.D.previous bg F.base i)
      (fun x => (F.D.a x.1,x.2)) s := by
  have hu : Profile.Carries h.target F.A (F.p+1) i s := fun η hη => (h.overlap i hs η hη).trans inf_le_left
  have hv : Profile.Carries h.target F.A (F.p+1) (prev i) s := fun η hη => (h.overlap i hs η hη).trans inf_le_right
  refine ⟨_,h.target,h.arc,h.origin.landing,h.origin.far.eventually hw,hu,hv,hl,fun hi => F.H.side_growth hi hs,
    fun hi => F.H.gap_pair F.base hi hs,by rw [h.read],?_,?_,fun _ hh => (hh h.origin.far).elim⟩
  · unfold previous Profile.lowerAt
    split
    · rw [h.bottom]
      have ha := (pilot_change ho h.origin.landing h.near h.offset).filter_mono hu.base
      filter_upwards [ha] with x hx
      simp only [Profile.bottom,h.place,h.anchor,comp_apply] at hx ⊢
      rw [hx]
    rw [h.read]
  rw [h.anchor,h.place];exact .rfl

end Hilbert16.Flags.RealProfile
