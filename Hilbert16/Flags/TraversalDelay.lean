module

public import Hilbert16.Flags.Traversal

@[expose] public section

/-! Increasing the initial shift of a survey does not change
its single-ray vanishing identities. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}



variable {T W X}

theorem Similar.delay (h : T.Similar W) (d : ℕ) : (T.delay d).Similar W := by
  intro i t
  filter_upwards [h i t] with ε hh
  obtain ⟨C,hC⟩ := hh
  exact ⟨C,hC.filter_mono (T.delay_le d _ _)⟩

theorem Weights.delay (h : T.Weights W) (d : ℕ) : (T.delay d).Weights W := by
  refine ⟨fun i t ε he => ?_,h.fixed⟩
  obtain ⟨ha,⟨C,hC,K,hK,hg⟩,e,he,r,hr,hf⟩ := h.regular i t ε he
  exact ⟨ha.filter_mono (T.delay_le d _ _),⟨C,hC,K,hK,hg.filter_mono (T.delay_le d _ _)⟩,
    e,he,r,hr,hf.filter_mono (T.delay_le d _ _)⟩

omit [NormedSpace ℂ Y] in
theorem Endpoints.delay (h : T.Endpoints X K) (d : ℕ) : (T.delay d).Endpoints X K :=
  ⟨h.compact,h.mem.filter_mono (T.delay_le d _ _)⟩

theorem Traversal.delay (h : T.Traversal W X J D) (d : ℕ) : (T.delay d).Traversal W X J D := by
  obtain ⟨K,hK,he⟩ := h.ends
  exact ⟨h.legal,h.travel.delay d,⟨K,hK,he.delay d⟩,h.similar.delay d,h.weights.delay d,h.selections,
    h.side.filter_mono (T.delay_le d _ _)⟩

end Hilbert16.Flags.Layout.Moving
