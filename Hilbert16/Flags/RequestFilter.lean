module

public import Hilbert16.Flags.RecedingRequest

@[expose] public section

/-! The universal filter of receding requests with a given
accuracy constant. No bound on the horizontal place is needed. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ} {y : ι→ℝ} {Q : β→Request ι d} {C : ℝ} {m : Filter β}

def requests (y : ι→ℝ) (d : ℕ) (C : ℝ) : Filter (Request ι d) :=
  comap center (𝓝 y) ⊓ comap jets (𝓝 0) ⊓ comap (im ∘ place) (𝓝 0) ⊓ 𝓟 {q | q.close C}

lemma tendsto_requests : Tendsto Q m (requests y d C) ↔ Receding Q y C m := by
  unfold requests
  constructor
  · intro h
    exact ⟨tendsto_comap_iff.mp (h.mono_right ((inf_le_left.trans inf_le_left).trans inf_le_left)),
      tendsto_comap_iff.mp (h.mono_right ((inf_le_left.trans inf_le_left).trans inf_le_right)),
      (show Tendsto ((im ∘ place) ∘ Q) m (𝓝 0) from tendsto_comap_iff.mp (h.mono_right (inf_le_left.trans inf_le_right))),
      tendsto_principal.mp (h.mono_right inf_le_right)⟩
  intro h
  exact le_inf (le_inf (le_inf (tendsto_comap_iff.mpr h.value) (tendsto_comap_iff.mpr h.jets))
    (tendsto_comap_iff.mpr h.height)) (tendsto_principal.mpr h.accurate)

lemma Receding.requests (h : Receding Q y C m) : Tendsto Q m (Request.requests y d C) :=
  tendsto_requests.mpr h

lemma requests.receding (y : ι→ℝ) (d : ℕ) (C : ℝ) : Receding id y C (requests y d C) :=
  tendsto_requests.mp tendsto_id

instance requests.neBot (y : ι→ℝ) (d : ℕ) (C : ℝ) : (requests y d C).NeBot := by
  let q : Request ι d := ⟨0,lift y,y,0⟩
  have ht : q.taylor=q.target := by
    ext i
    simp [q,taylor,Complexify.lift]
  have h : Receding (fun _ : Unit => q) y C (pure ()) :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,.of_forall fun _ => by rw [close,ht];simp [q]⟩
  exact h.requests.neBot

end Hilbert16.Flags.Gaussian.Request

