module

public import Hilbert16.Flags.FibrePath

@[expose] public section

/-! Uniform derivative bounds, damped errors and agreement
on the active part pass to the fixed-anchor family. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
local notation "𝒰" => SProd.sprod e (atTop : Filter ℝ)

open Expansion
variable {T}
attribute [local irreducible] points TestPath.zone


lemma Costs.fibre {F : (β × γ) × ℂ → ℂ} (h : T.Costs i 0 (T.zone i) F) :
    ∀ᶠ a in m,(T.fibre a).Costs i 0 ((T.fibre a).zone i) (focus a F) := by
  obtain ⟨δ,hd,r,hr,h⟩ := h
  exact (T.fibre_each h).mono fun _ hv => ⟨δ,hd,r,hr,hv⟩

lemma Restores.fibre (h : T.Restores bg i g) :
    ∀ᶠ a in m,(T.fibre a).Restores bg i (focus a g) := by
  choose C hC using h.bound
  filter_upwards [T.fibre_each h.expression,eventually_all.mpr (fun j => T.fibre_each (h.smooth j)),
    eventually_all.mpr (fun j => T.fibre_each (hC j)),eventually_all.mpr (fun j => (h.defect j).fibre),
    T.fibre_each h.cover] with a he hs hb hc hh
  exact ⟨he,hs,fun j => ⟨C j,hb j⟩,hc,hh⟩


omit [Fintype ι] in
theorem RapidTrack.fibre [e.NeBot] (h : T.RapidTrack i g) : ∀ᶠ a in m,(T.fibre a).Tracks i (focus a g) := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i
  swap
  · exact .of_forall fun _ ha => (hj ha).elim
  obtain ⟨r,hr,C,hC⟩ := h j hj
  filter_upwards [T.fibre_each hC] with a ha _
  have h : Decays ((T.fibre a).points 0 ((T.fibre a).zone i)) ((T.fibre a).re i)
      (coord j ∘ focus a g - (T.fibre a).Z j) := ⟨r,hr,C,ha⟩
  exact h.tendsto ((T.fibre a).re_large i 0)


variable {X Y' : (β × γ) × ℂ → Y}
theorem AgreesAt.fibre (h : T.AgreesAt i X Y') : ∀ᶠ a in m,(T.fibre a).AgreesAt i (focus a X) (focus a Y') := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.slicing h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.fibre a).active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)

end Hilbert16.Flags.Layout.Moving
