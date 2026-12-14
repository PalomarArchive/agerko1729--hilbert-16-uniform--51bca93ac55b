module

public import Hilbert16.Flags.RecedingArc

@[expose] public section

/-! Jets of the provisional background on whole shrinking complex discs. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))

local notation "Q" => P.provision bg w F φ d
local notation "X" => P.scene bg Q v
local notation "Y" => scene (ha.disc hb v hr) bg (Q ∘ Prod.fst) (im ∘ Prod.snd)
local notation "z" => P.atHeight v

include hg hs hp hi ha hb hv hr
lemma Data.provision_disc (hj : L.dep j) :
    ∀ᶠ x in m, ∀ u ∈ closedBall (z x) (r x), ∀ t ∈ closedBall (z x) (r x),
      ‖bg j (Q x u) - bg j (Q x t)‖ ≤ ‖u-t‖ := by
  let S := ha.disc hb v hr
  obtain ⟨hS,hB⟩ := ha.in_disc hb v hr
  have ht : Tendsto (im ∘ z) m (𝓝 0) := by simpa only [comp_def,atHeight,point_im] using hv
  have hq := hS.provision_bg hg hs hp hi (surround.height hr ht) hB 1 d hj
  have h₀ : ∀ᶠ a in surround m z r,
      DifferentiableAt ℝ (bg j ∘ Q a.1) a.2 ∧ ‖fderiv ℝ (bg j ∘ Q a.1) a.2‖ ≤ 1 := by
    filter_upwards [hq.smooth,(hq.jets 1 one_pos le_rfl).eventually_le_const one_pos] with a hx hq
    change ContDiffAt ℝ 1 (bg j ∘ Q a.1) (Flags.point a.2.re a.2.im) at hx
    change ‖iteratedFDeriv ℝ 1 (bg j ∘ Q a.1) (Flags.point a.2.re a.2.im)‖ ≤ 1 at hq
    rw [point_re_im] at hx hq
    rw [norm_iteratedFDeriv_one] at hq
    exact ⟨hx.differentiableAt one_ne_zero,hq⟩
  filter_upwards [surround.every.mp h₀] with x hx u hu t ht
  have he := (convex_closedBall (z x) (r x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun a ha => (hx a ha).1) (fun a ha => (hx a ha).2) ht hu
  simpa only [comp_apply,one_mul] using he

end Hilbert16.Flags.Layout.ArcCenters
