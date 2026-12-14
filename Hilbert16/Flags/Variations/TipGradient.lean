module

public import Hilbert16.Flags.Variations.Tip
public import Hilbert16.Flags.Variations.GradientLimit

@[expose] public section

/-! On an ordinary end section the real gradient agrees
exactly with the complex slope. -/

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

variable {T : GraphTangent n ι} {c : ℂ} {J : Set (ι → ℂ)} {D : Tree n (ι → ℂ) 0}

theorem TipFollowing.gradient_eq
    (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ y (fun _ => d) T d)
    (hy : y ∈ J) (hD : D.Legal J) :
    ∀ᶠ x in l,fderiv ℝ (D.root ∘ γ x.1) x.2 = DiscEstimate.gradient (T.sense L bg 0 D.root (uncurry γ x)) := by
  filter_upwards [(h 1 (by simp)).derivative (L:=L) (bg:=bg) hy hD,
    (h Complex.I (by simp)).derivative (L:=L) (bg:=bg) hy hD] with x h₁ h₂
  rw [real_columns (fderiv ℝ _ _),real_columns (DiscEstimate.gradient _),h₁.2,h₂.2]
  simp only [DiscEstimate.gradient,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    mul_one,one_mul,mul_comm _ Complex.I]

theorem TipFollowing.gradient
    (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ y (fun _ => d) T d)
    (hy : y ∈ J) (hD : D.Legal J)
    (ht : Tendsto (T.sense L bg 0 D.root ∘ uncurry γ) l (𝓝 c)) :
    Tendsto (fun x => fderiv ℝ (D.root ∘ γ x.1) x.2) l (𝓝 (DiscEstimate.gradient c)) :=
  (ht.smul_const (ContinuousLinearMap.id ℝ ℂ)).congr'
    ((TipFollowing.gradient_eq (L:=L) (bg:=bg) h hy hD).mono fun _ h => h.symm)

end Hilbert16.Flags.Response

