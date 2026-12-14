module

public import Hilbert16.Flags.SeamRequest

@[expose] public section

/-! Receding requests need the finite jet on the real
slice through each designated point. Independent
variations in a search disc retain that information. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}


variable {g : β → ℂ → ι → ℂ} {q : β → ℂ} {b : β → ι→ℂ} {C : ℝ}

structure Seeded (m : Filter β) (y : ι→ℝ) (d : ℕ) (g : β → ℂ → Y) (q : β → ℂ) (b : β → Y) : Prop where
  regular : ∀ᶠ x in m,AnalyticAt ℂ (g x) (q x).re ∧ ∀ᶠ u : ℝ in 𝓝 (q x).re,lift (retract (g x u)) = g x u
  value : Tendsto (fun x => g x (q x).re) m (𝓝 (lift y))
  jets : ∀ k,0 < k → k ≤ d+2 → Tendsto (fun x => iteratedDeriv k (g x) ((q x).re:ℂ)) m (𝓝 0)
  height : Tendsto (Complex.im ∘ q) m (𝓝 0)
  accurate : ∃ C,∀ᶠ x in m,‖b x-predict d (g x) (q x)‖ ≤ C*|(q x).im|^(d+3)

variable (h : Seeded m y d g q b)
local notation "Q" => (fun x => request d (g x) (q x) (b x))
include h

theorem Seeded.recedes : ∃ C,Gaussian.Request.Receding Q y C m := by
  obtain ⟨C,hC⟩ := h.accurate
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨C,ht.continuousAt.tendsto.comp h.value,tendsto_pi_nhds.mpr fun j => ?_,h.height,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.jets (j.val+1) (by omega) (by omega))
  filter_upwards [hC,h.regular] with x hc ha
  exact request_close ha.1 ha.2 hc

theorem Seeded.comp {κ : Type} {l' : Filter κ} {v : κ → β} (hv : Tendsto v l' m) :
    Seeded l' y d (g ∘ v) (q ∘ v) (b ∘ v) :=
  ⟨hv.eventually h.regular,h.value.comp hv,fun k hk hu => (h.jets k hk hu).comp hv,h.height.comp hv,
    h.accurate.imp fun _ ha => hv.eventually ha⟩

theorem Seeded.move {w : β → ι→ℂ} (he : ∀ᶠ x in m,‖w x-b x‖ ≤ C*|(q x).im|^(d+3)) :
    Seeded m y d g q w := by
  obtain ⟨C',hc⟩ := h.accurate
  refine ⟨h.regular,h.value,h.jets,h.height,C+C',?_⟩
  filter_upwards [he,hc] with x he hc
  rw [add_mul]
  have ht := dist_triangle (w x) (b x) (predict d (g x) (q x))
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add he hc)

theorem Seeded.disc {R : β → ℝ} (hr : ∀ᶠ x in m,R x ≤ C*|(q x).im|^(d+3)) (v : Y) :
    Seeded (discs m R) y d (g ∘ Prod.fst) (q ∘ Prod.fst) (fun x => b x.1+x.2 • v) := by
  apply (h.comp discs.base).move (C:=C*‖v‖)
  filter_upwards [discs.width,discs.base.eventually hr] with x hx hr
  rw [comp_apply,comp_apply,add_sub_cancel_left,norm_smul,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hx.trans hr) (norm_nonneg _)

end Deck

end Hilbert16.Flags.Layout
