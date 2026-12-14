module

public import Hilbert16.Flags.Path

@[expose] public section

/-! Recession may take place in the family of anchors
or along the forward ray of one prepared anchor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
variable {α β γ : Type*} {l : Filter α} {m : Filter β} {s : Filter γ}
  {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : β → α} {u v : β → ℝ} {π : γ → β}

def FixedAnchor (x : α) := L.Ready x ∧ 1 ≤ L.anchorLog 0 x

lemma fixed_anchors [l.NeBot] : ∀ᶠ x in l,L.FixedAnchor x :=
  L.eventually_ready.and ((L.grows_anchorLog 0).eventually_ge_atTop 1)

def Approach (m : Filter β) (a : β → α) (u : β → ℝ) :=
  Tendsto a m l ∨ ∃ x,L.FixedAnchor x ∧ a =ᶠ[m] (fun _ => x) ∧ Tendsto u m atTop

variable {L} (h : L.Approach m a u)
include h

lemma Approach.anchors [l.NeBot] : ∀ᶠ x in m,L.FixedAnchor (a x) := by
  rcases h with h|⟨x,hx,he,_⟩
  · exact h.eventually L.fixed_anchors
  filter_upwards [he] with t ht
  rw [ht];exact hx

lemma Approach.comp (hp : Tendsto π s m) : L.Approach s (a ∘ π) (u ∘ π) := by
  rcases h with h|⟨x,hx,he,hu⟩
  · exact .inl (h.comp hp)
  exact .inr ⟨x,hx,hp.eventually he,hu.comp hp⟩

lemma Approach.shift (hp : Tendsto u m atTop → Tendsto v m atTop) : L.Approach m a v := by
  rcases h with h|⟨x,hx,he,hu⟩
  · exact .inl h
  exact .inr ⟨x,hx,he,hp hu⟩

lemma Approach.forward {C : ℝ} (hp : ∀ᶠ x in m,u x - C ≤ v x) : L.Approach m a v :=
  h.shift fun hu => tendsto_atTop_mono' _ hp (hu.atTop_add (tendsto_const_nhds (x := -C)))

lemma Approach.constant {b : ℝ} (he : ∀ᶠ x in m,u x ≤ b) : Tendsto a m l := by
  rcases h with h|⟨_,_,_,h⟩
  · exact h
  rcases m.eq_or_neBot with hm|hm
  · rw [hm];exact tendsto_bot
  obtain ⟨_,h₁,h₂⟩ := (he.and (h.eventually_gt_atTop b)).exists
  exact (h₂.not_ge h₁).elim

end Hilbert16.Flags.Layout

