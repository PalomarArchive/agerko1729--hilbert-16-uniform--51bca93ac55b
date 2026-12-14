module

public import Hilbert16.Flags.JointLifted

@[expose] public section

/-! Stability bound for the scalar parameter and the full
restored input at any trial point on the disc. -/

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
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))

open Implicit
theorem Move.distance (h : P.Move bg T v D F y i s e) :
    ∃ C,0 ≤ C ∧ ∀ᶠ x in e,𝓕 (𝒩 i x) = 0 ∧ ∀ w,‖w‖ ≤ R s x →
      ‖w - θ i x‖ + ‖(𝒰 i x w).2-(𝒩 i x).2‖ ≤ C * ‖𝓕 (𝒰 i x w)‖ := by
  obtain ⟨⟨H,hH⟩,⟨hg,⟨S,hS⟩,c,W,hW⟩,C,hC,hv⟩ := inspected_disc h.inspected
  let J := DiscEstimate.gradient c⁻¹
  have ht := h.captured.search hH hg hS (hW.mono fun _ h => h.1)
  have hp := h.captured.healthy hH hg
  have hl := h.captured.lipschitz hp hH hg hC hv
  have hr := discs.every.mp (h.captured.pivot_reads hH hS)
  refine ⟨(1+2*(C+1))*(2*‖J‖),by positivity,?_⟩
  filter_upwards [h.lifted,ht,hl,hr] with x hx ht hl hr
  let g := fun w => pivot L bg (i.val+1) D v (P.restore L bg (i.val+1)) (lowerPoint i (𝒂 x),w)
  have hw' (w : ℂ) (hw : ‖w‖ ≤ R s x) : g w = 𝓕 (𝒰 i x w) := (hr w hw).eq_of_nhds
  have he : 𝒰 i x (θ i x) = 𝒩 i x := hx.2.1
  have hb : g (θ i x) = 0 := hx.2.2
  constructor
  · rw [← he,← hw' _ hx.1,hb]
  intro w hw
  have ht := ht.1.distance (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hx.1)
  change dist w (θ i x) ≤ ‖J‖/(1-((1/2:NNReal):ℝ))*‖g w-g (θ i x)‖ at ht
  rw [dist_eq_norm,hb,hw' _ hw,sub_zero,show ‖J‖/(1-((1/2:NNReal):ℝ))=2*‖J‖ by norm_num;ring] at ht
  have hu := hl (θ i x) w hx.1 hw
  change ‖(𝒰 i x w).2-(𝒰 i x (θ i x)).2‖ ≤ _ at hu
  rw [he] at hu
  calc
    _ ≤ (1+2*(C+1))*‖w-θ i x‖ := by linarith only [hu]
    _ ≤ (1+2*(C+1))*(2*‖J‖*‖𝓕 (𝒰 i x w)‖) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := (mul_assoc ..).symm

end Profile
end Hilbert16.Flags.Layout
