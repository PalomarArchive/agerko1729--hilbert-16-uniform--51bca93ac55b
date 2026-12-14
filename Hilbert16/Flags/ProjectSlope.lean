module

public import Hilbert16.Flags.FlatSlope
public import Hilbert16.Flags.SlopeUnit

@[expose] public section

/-! On a solved path the uncharged equation has derivative
zero. This recovers every ambient velocity modulo flat
errors by projecting the independent directions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
open Spectrum Grade
variable {I : Type} [Fintype I] (S : I → GraphTangent n ι) (q : ℕ) (x : β → Point n (ι→ℂ))
  (z : β → ℂ) (hz : Tendsto (Complex.re ∘ z) m atTop)
  (a : I → β → ℂ) (b : β → ℂ) (e : ι → β → ℂ)
local notation "H" => valueGrade hz

def velocities (j : ι) := T.row q j ∘ x
def readings (j : ι) := Response.sense L bg (0,Pi.single j 1) (D.centralBranch (q+1)).root ∘ x

theorem partialRow_dot : T.partialRow L bg D (q+1) ∘ x =
    dot (T.velocities q x) (readings L bg D q x) := by
  ext; simp [partialRow,sense,velocities,readings,dot]

theorem constrain_velocities (j : ι) :
    (T.constrain L bg V D).velocities q x j = restrictSlope (T.velocities q x) (V.velocities q x)
      (readings L bg D q x) (V.partialRow L bg D (q+1) ∘ x)⁻¹ j := by
  rw [restrictSlope,← partialRow_dot]
  rfl

variable {L bg z V D S q x}

theorem project (hn : ∀ᶠ r in m,V.partialRow L bg D (q+1) (x r) ≠ 0)
    (hk : (H).Priced (V.partialRow L bg D (q+1) ∘ x)⁻¹)
    (hv : ∀ j,(H).Priced (V.velocities q x j))
    (hr : ∀ j,(H).Priced (readings L bg D q x j))
    (he : dot e (readings L bg D q x) ∈ (H).flat)
    (ht : ∀ j,e j-(∑ i,a i*(S i).velocities q x j)-b*V.velocities q x j ∈ (H).flat) :
    ∀ j,e j-∑ i,a i*((S i).constrain L bg V D).velocities q x j ∈ (H).flat := by
  let t := V.partialRow L bg D (q+1) ∘ x
  have h : b*(1-dot (V.velocities q x) (readings L bg D q x)*t⁻¹) ∈ (H).flat := by
    rw [← partialRow_dot]
    intro c;apply Implicit.Rate.zero
    filter_upwards [hn] with r h
    change b r*(1-t r*(t r)⁻¹)=0
    rw [mul_inv_cancel₀ (show t r ≠ 0 from h),sub_self,mul_zero]
  have h₁ := Grade.restrict_flat a b (fun i => (S i).velocities q x) _ _ _ e hk hv hr h he ht
  intro j
  simp only [constrain_velocities]
  exact h₁.2 j
end GraphTangent
end Hilbert16.Flags.Layout
