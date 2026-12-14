module

public import Hilbert16.Flags.Variations.Following
public import Hilbert16.Flags.Variations.GradientLimit

@[expose] public section

/-! Recover the differential of a prepared row on a restored
complex disc from the slope on its actual profile. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × ℂ)} {U : κ × ℂ → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → ℂ → Point n (ι → ℂ)}
    {place : κ × ℂ → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

variable {T : GraphTangent n ι} {Z : κ × ℂ → ℂ} {c : ℂ}

theorem Following.gradient (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),Following H bg y Z (fun _ => d) T d)
    (hs : samples L i (uncurry γ) place bg F S l)
    (ht : Tendsto (T.sense L bg (i.val+1) F ∘ uncurry γ) l (𝓝 c)) :
    Tendsto (fun x => fderiv ℝ (F ∘ γ x.1) x.2) l (𝓝 (DiscEstimate.gradient c)) := by
  have hd (d) (hm : d ∈ ({1,Complex.I} : Set ℂ)) :
      Tendsto (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d) l (𝓝 (d*c)) :=
    gradient_column d (h d hm).large ht ((h d hm).defect hs 2)
  exact gradient_of_columns (by simpa only [one_mul] using hd 1 (by simp)) (hd Complex.I (by simp))

end Hilbert16.Flags.Response

