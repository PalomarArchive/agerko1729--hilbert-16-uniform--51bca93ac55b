module

public import Hilbert16.Flags.ProfileBounds

@[expose] public section

/-! At a fixed point, the ordinary velocity and the slope
of a pivot depend complex linearly on the initial direction. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ} {x : Point n (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} {R H : L.Register bg y} {J K : Set (ι→ℂ)}
local notation "𝕖" => (fun k => (Pi.single k (1:ℂ) : Y))

theorem speed_step (w : Y) (E : Tree n Y (n+1)) :
    (P.step w E).speed L bg i v x =
      P.speed L bg i v x - (P.slope L bg v E i x * (P.slope L bg w E i x)⁻¹) • P.speed L bg i w x := rfl

lemma slope_basis_of_speed
    (hu : ∀j,P.speed L bg i v x j = ∑ k,v k * P.speed L bg i (𝕖 k) x j) (D : Tree n Y (n+1)) :
    P.slope L bg v D i x = ∑ k,v k * P.slope L bg (𝕖 k) D i x := by
  let r := fun k => Response.sense L bg (0,𝕖 k) (D.centralBranch (i.val+1)).root x
  have hr (w : Y) : P.slope L bg w D i x = ∑ k,P.speed L bg i w x k * r k := by
    simp only [slope,GraphTangent.partialRow,GraphTangent.sense,Finset.sum_apply,Pi.mul_apply,speed,r]
  simp_rw [hr,hu,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem speed_basis (P : Profile n ι) (v : Y) :
    ∀j,P.speed L bg i v x j = ∑ k,v k * P.speed L bg i (𝕖 k) x j := by
  induction P with
  | empty => intro j;simp [speed,motion,Pi.single_apply]
  | step P w E ih =>
    intro j
    have ht := slope_basis_of_speed ih E
    simp only [speed_step,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih,ht,
      mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

theorem slope_basis (P : Profile n ι) (v : Y) :
    P.slope L bg v D i x = ∑ k,v k * P.slope L bg (𝕖 k) D i x :=
  slope_basis_of_speed (P.speed_basis v) D

theorem slope_bound {b : ℝ} (hu : ∀ k,‖P.slope L bg (𝕖 k) D i x‖ ≤ b) (v : Y) :
    ‖P.slope L bg v D i x‖ ≤ (Fintype.card ι * b) * ‖v‖ := by
  rw [slope_basis P v]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : ι,‖v‖*b := Finset.sum_le_sum fun k _ => by
      rw [norm_mul];exact mul_le_mul (norm_le_pi_norm v k) (hu k) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp;ring

end Profile
end Hilbert16.Flags.Layout
