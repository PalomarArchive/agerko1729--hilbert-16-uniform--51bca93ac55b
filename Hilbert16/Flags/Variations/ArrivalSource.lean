module

public import Hilbert16.Flags.Variations.DeckSource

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


variable {a : α} {q : Option ℝ} {T : L.Moving m A B U p q}
  {Z : ℕ → β × ℂ → Point n (ι→ℂ)}

theorem trial_growth [m.NeBot] (h : T.MasterTrial y bg i (Z (i.val+1)))
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hU : 2 ≤ U) :
    SideGrowth y i (Z (i.val+1)) (T.flank i 0) := by
  obtain ⟨T',_,_,_,_,hQ,hr,_,he,hx⟩ := h.reaches_fence hc hU hA
  exact (hQ.fence_growth hc hr hA (hU.trans (lt_add_one U).le) he).congr hx

include ho
theorem Arrival.source [m.NeBot] (h : Arrival T bg y P a b Z k) (hw : a∈W) (ha : ∀ᶠ x in m,T.a x=a)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hU : 2 ≤ U)
    (hj : T.MasterTrial y bg i (Z (i.val+1))) (he : T.Linked bg Z) :
    P.Source L bg y A B U k W i (Z (i.val+1)) (Z i.val) (fun x => (a,x.2)) (T.flank i 0) := by
  have hu : Profile.Carries h.target A (U+1) i (T.flank i 0) := fun η hη => (h.overlap i η hη).trans inf_le_left
  have hv : Profile.Carries h.target A (U+1) (prev i) (T.flank i 0) := fun η hη => (h.overlap i η hη).trans inf_le_right
  have hg := trial_growth hj hc hA hU
  refine ⟨_,h.target,h.arc,h.landing,by rw [h.anchor];exact .of_forall fun _ => hw,hu,hv,hg.large,
    fun _ => hg,he i,(h.read i).joint (.inl rfl) (.inr rfl),?_,?_,?_⟩
  · unfold Profile.lowerAt
    split
    · rename_i hi
      subst i
      rw [Fin.val_zero,h.bottom]
      have ht := (pilot_change ho h.landing h.near h.offset).filter_mono hu.base
      filter_upwards [ht] with x hx
      simp only [Profile.bottom,h.place,h.anchor,comp_apply] at hx ⊢
      rw [hx]
    rename_i hi
    have hs : (prev i).val+1=i.val := by
      have : i.val≠0 := fun he => hi (Fin.ext he)
      simp only [prev];omega
    rw [←hs]
    exact (h.read (prev i)).joint (.inr rfl) (.inr rfl)
  · rw [h.anchor,h.place]
  intro hi _;subst i;exact h.margin ha

end Hilbert16.Flags.RealProfile
