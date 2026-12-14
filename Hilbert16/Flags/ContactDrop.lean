module

public import Hilbert16.Flags.ContactFamily
public import Hilbert16.Flags.ProfilePredict
public import Hilbert16.Flags.TrimmedJets

@[expose] public section

/-! Shortening a request before interpolating creates a
uniform disc of available independent trial parameters. -/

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


variable {g : β → ℂ → ι → ℂ} {q : β → ℂ} {b : β → ι→ℂ}
open Gaussian

theorem Seeded.drop (h : Seeded m y (d+1) g q b) : Seeded m y d g q b := by
  obtain ⟨C,hC⟩ := h.recedes
  refine ⟨h.regular,h.value,fun k hk hu => h.jets k hk (by omega),h.height,|C|+1,?_⟩
  filter_upwards [h.regular,hC.drop.accurate] with x hx ha
  change ‖b x-(ask d (g x) (q x)).taylor‖ ≤ _ at ha
  rwa [ask_exact _ _ _ hx.1 hx.2] at ha

theorem Seeded.lower (h : Seeded m y d g q b) (hd : k ≤ d) : Seeded m y k g q b := by
  induction d with
  | zero => have he : k=0 := by omega
            rwa [he]
  | succ d ih =>
    by_cases he : k=d+1
    · rwa [he]
    exact ih h.drop (by omega)

theorem predictFrom_offset {P : Profile n ι} (h : AnalyticAt ℂ φ z.re) (h' : AnalyticAt ℂ ψ z.re)
    (he : ∀ᶠ x : ℝ in 𝓝 z.re,φ x-ψ x ∈ P.offsets) (d : ℕ) :
    predictFrom d φ ψ z-ψ z ∈ P.offsets := by
  rw [predictFrom,add_sub_cancel_left,← predict_sub h h']
  exact predict_offset (h.sub h') he d

omit [Fintype ι] in
theorem predictFrom_axis (φ ψ : ℂ → Y) (d : ℕ) (u : ℝ) : predictFrom d φ ψ u = φ u := by
  rw [predictFrom,predict_axis,predict_axis,add_sub_cancel]

omit [Fintype ι] in
theorem predictFrom_error (φ ψ : ℂ → Y) (d : ℕ) (z : ℂ) :
    predictFrom d φ ψ z-predict d φ z = ψ z-predict d ψ z := by
  unfold predictFrom;abel

end Deck

end Hilbert16.Flags.Layout
