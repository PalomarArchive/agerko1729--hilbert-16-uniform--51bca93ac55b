module

public import Hilbert16.Flags.ProfileRows

@[expose] public section

/-! Velocity on a finite triangular profile. It suffices to
control the partial derivatives of the individual constraints
along the profile and their regular vertical slopes. -/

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
open Spectrum Grade GraphTangent
namespace Profile
variable (L bg) (q : ℕ) (x : β → Point n (ι→ℂ))
    {z : β → ℂ} (hz : Tendsto (Complex.re ∘ z) m atTop)
    (e : ι → β → ℂ)
local notation "H" => valueGrade hz

def OnShell : Profile n ι → Prop
  | .empty => True
  | .step P v D =>
    let V := P.motion L bg v
    OnShell P ∧ (∀ᶠ r in m,V.partialRow L bg D (q+1) (x r) ≠ 0) ∧
    (H).Priced (V.partialRow L bg D (q+1) ∘ x)⁻¹ ∧
    (∀ j,(H).Priced (V.velocities q x j)) ∧ (∀ j,(H).Priced (readings L bg D q x j)) ∧
    dot e (readings L bg D q x) ∈ (H).flat

variable {L bg q x hz e} {P : Profile n ι}
    {I : Type} [Fintype I] (a : I → β → ℂ) (w : I → ι → ℂ)

theorem OnShell.project (h : P.OnShell L bg q x hz e)
    (hv : ∀ᶠ r in m,(fun j => e j r - ∑ i,a i r * w i j) ∈ P.offsets) :
    ∀ j,e j - ∑ i,a i*(P.motion L bg (w i)).velocities q x j ∈ (H).flat := by
  induction P generalizing I with
  | empty =>
    intro j t
    refine Implicit.Rate.zero ?_
    filter_upwards [hv] with r hr
    have ht := congrFun (show (fun j => e j r - ∑ i,a i r * w i j) = 0 from hr) j
    simpa only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,motion,velocities,comp_apply,Pi.zero_apply] using ht
  | step P v D ih =>
    let g := fun r j => e j r - ∑ i,a i r * w i j
    let b := fun r => if t : ∃ c : ℂ,g r-c • v ∈ P.offsets then t.choose else 0
    let u : I ⊕ Unit → β → ℂ := Sum.elim a (fun _ => b)
    let d : I ⊕ Unit → ι → ℂ := Sum.elim w (fun _ => v)
    have hd : ∀ᶠ r in m,(fun j => e j r - ∑ i,u i r*d i j) ∈ P.offsets := by
      filter_upwards [hv] with r hr
      change ∃ c : ℂ,g r - c • v ∈ P.offsets at hr
      have hg : g r - b r • v ∈ P.offsets := by
        simp only [b,dite_eq_left hr];exact hr.choose_spec
      convert hg using 1
      ext j
      simp [u,d,Fintype.sum_sum_type,g,sub_add_eq_sub_sub]
    obtain ⟨hP,hn,hk,hw,hr,he⟩ := h
    have hi := ih u d hP hd
    have h₁ (j) : e j-(∑ i,a i*(P.motion L bg (w i)).velocities q x j)-b*(P.motion L bg v).velocities q x j ∈ (H).flat := by
      simpa [u,d,Fintype.sum_sum_type,sub_add_eq_sub_sub] using hi j
    exact GraphTangent.project hz a b e hn hk hw hr he h₁

end Profile
end Hilbert16.Flags.Layout
