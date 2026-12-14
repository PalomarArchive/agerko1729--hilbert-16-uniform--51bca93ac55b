module

public import Hilbert16.Flags.Variations.Response
public import Hilbert16.Flags.ProjectSlope

@[expose] public section

/-! A solved row has zero derivative along a trial path. The true
velocity therefore annihilates its ordinary response up to flat error. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {d : E} {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

open Spectrum
variable {D : Tree n (ι → ℂ) (n+1)} {Z : κ × E → ℂ}
  {q : ℕ}
local notation "W" => Complex.re ∘ Z
local notation "G" => Tree.root (D.centralBranch (q+1))

theorem Sliding.on_shell (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg G S l) (hz : Tendsto (W) l atTop)
    (hp : H.masks.Surplus (W)) (hv : ExpBound l (W) (velocity γ d))
    (hf : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,G (γ x.1 t) = 0) :
    Grade.dot (fun j x => velocity γ d x j) (GraphTangent.readings L bg D q (uncurry γ))
      ∈ (valueGrade hz).flat := by
  intro a
  apply (hg.response h hs hz hp hv a).neg.congr
  filter_upwards [hf] with x hx
  have ht : G ∘ γ x.1 =ᶠ[𝓝 x.2] fun _ => 0 := hx
  rw [ht.fderiv_eq,fderiv_const_apply,zero_apply,zero_sub,neg_neg]
  simp only [Grade.dot,Finset.sum_apply,Pi.mul_apply,GraphTangent.readings,comp_apply,Response.response]

end Hilbert16.Flags.Response
