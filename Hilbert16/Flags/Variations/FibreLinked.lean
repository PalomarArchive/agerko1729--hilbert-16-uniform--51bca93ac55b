module

public import Hilbert16.Flags.FibrePath
public import Hilbert16.Flags.Variations.Linked

@[expose] public section

/-! Sending a family along one prepared anchor preserves the
positive ordinary gap between consecutive representations. -/

noncomputable section
open Function Set Filter Topology Complex 
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  {T : L.Moving (m ×ˢ e) A B U p drift}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : ℕ → (β × γ) × ℂ → Point n (ι→ℂ)}

lemma flank_fibre {K : (β × γ) × ℂ → Prop} (h : ∀ᶠ x in T.flank i 0,K x) :
    ∀ᶠ x in m,∀ᶠ z in (T.fibre x).flank i 0,K ((x,z.1.1),z.2) := by
  obtain ⟨δ,hd,hδ⟩ := h
  filter_upwards [T.fibre_each hδ] with a ha
  exact ⟨δ,hd,ha⟩

theorem Linked.fibre (h : T.Linked bg g) : ∀ᶠ a in m,(T.fibre a).Linked bg (fun j => focus a (g j)) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i=0
  · exact .of_forall fun _ h => (h hi).elim
  obtain ⟨t,ht,C,hC⟩ := h i hi
  exact (flank_fibre hC).mono fun _ he _ => ⟨t,ht,C,he⟩

end Hilbert16.Flags.Layout.Moving

