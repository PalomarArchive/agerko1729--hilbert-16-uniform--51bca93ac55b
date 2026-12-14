module

public import Hilbert16.Flags.ProfileRegular
public import Hilbert16.Flags.ProfileBall
public import Hilbert16.Flags.ScalarBall

@[expose] public section

/-! Uniform Newton trials on shrinking complex discs.
Earlier profile solutions are needed on the trials.
All analytic estimates are made on the solved graph. -/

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

open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝓜" => H.masks
local notation "𝓦" => Complex.re ∘ Z
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡

variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
local notation "Γ" => (fun x => P.arc L bg i v (a x))
local notation "𝒚" => uncurry Γ
local notation "𝒙" => (fun x : κ × ℂ => lowerPoint i (𝒚 x))
local notation "𝒂" => (fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
local notation "𝓙" => J.masks

variable {p₀ : ℂ} {W : DiscEstimate.Window p₀}
    {μ : Filter κ} {R S₁ r₁ : κ → ℝ}
local notation "Ωd" => discs μ R
variable {H₀ : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t (discs μ R)}
local notation "𝒖" => lowerPoint i ∘ a
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "𝓝f" => (fun x w => 𝓚 ((𝒖) x,w))
local notation "A₀" => DiscEstimate.gradient p₀⁻¹
local notation "𝓝s" => (fun x => nearestZero (𝓝f x))


theorem Captured.healthy (hr : P.Captured L bg i v a e) (h : Active J bg c) (hg : P.Guarded L bg i 𝒚 t e) :
    P.Healthy bg J := hg.healthy h ((hr.solves h hg).mono fun _ h => h.self_of_nhds)

theorem Captured.search (hr : P.Captured L bg i v a Ωd) (h : Active H₀ bg c)
    (hg : P.Guarded L bg i 𝒚 t Ωd) (hf : samples L i 𝒚 t bg 𝓕 S Ωd)
    (hw : ∀ᶠ x in Ωd,P.slope L bg v D i (𝒚 x) ∈ W.domain) :
    ∀ᶠ x in μ,Trial (𝓝f x) A₀ (1/2) (Metric.closedBall 0 (R x)) ∧
      ∀ w,‖w‖ ≤ R x → ContDiffAt ℝ 1 𝓚 ((𝒖) x,w) ∧ IsUnit (ds 𝓚 ((𝒖) x,w)) := by
  have hp := hr.healthy h hg
  have he := W.apply hw (hr.jacobian hp h hg hf)
  have hi : Injective (A₀) := fun _ _ h => mul_left_cancel₀ (inv_ne_zero W.unit) h
  filter_upwards [discs.every.mp ((hr.pivot_smooth hp h hf 1).and he)] with x hx
  have hd (w : ℂ) (hw : ‖w‖ ≤ R x) : HasFDerivAt (𝓝f x) (ds 𝓚 ((𝒖) x,w)) w :=
    ((hx w hw).1.differentiableAt (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right _ _)
  refine ⟨⟨by norm_num,hi,convex_closedBall _ _,fun w hw => (hd w (mem_closedBall_zero_iff.mp hw)).differentiableAt,?_⟩,
    fun w hw => ⟨(hx w hw).1,(hx w hw).2.2.1⟩⟩
  intro w hw
  have he := mem_closedBall_zero_iff.mp hw
  rw [(hd w he).fderiv];exact (hx w he).2.1

theorem capture_extend {F : Y →L[ℂ] ℂ}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ∀ᶠ x in Ωd,P.Capture L bg (i.val+1) (shift v (𝒂 x) x.2) (S₁ x.1))
    (h : Active H₀ bg c) (hg : P.Guarded L bg i 𝒚 t Ωd) (hf : samples L i 𝒚 t bg 𝓕 S Ωd)
    (hw : ∀ᶠ x in Ωd,P.slope L bg v D i (𝒚 x) ∈ W.domain)
    (hb : ∀ᶠ x in μ,‖F‖*r₁ x ≤ R x ∧ r₁ x+R x*‖v‖ ≤ S₁ x)
    (hz : ∀ᶠ x in μ,2*‖A₀ (𝓝f x 0)‖ ≤ R x)
    (hd : ∀ᶠ x in μ,∀ w,‖w‖ ≤ 2*‖A₀ (𝓝f x 0)‖ → ‖(Γ x w).2-(a x).2‖ < r₁ x) :
    ∀ᶠ x in μ,(P.step v D).Capture L bg (i.val+1) ((𝒖) x) (r₁ x) ∧
      (P.step v D).restore L bg (i.val+1) ((𝒖) x) = (Γ x (𝓝s x)).2 ∧ ‖𝓝s x‖ ≤ 2*‖A₀ (𝓝f x 0)‖ := by
  have hc : P.Captured L bg i v a Ωd := hr.mono fun _ h => ⟨_,h⟩
  filter_upwards [hc.search h hg hf hw,discs.every.mp hr,hb,hz,hd] with x hx hr hb hz hd
  obtain ⟨hn,he,hu⟩ := discs.bounded_solve hx.1 hz
  have hh := hn.trans hz
  obtain ⟨h₁,h₂⟩ := Capture.ball (u:=(𝒖) x) hF hb.1 hb.2 (fun t ht => ⟨hr t ht,(hx.2 t ht).1.continuousAt⟩)
    hh he hu (hx.2 _ hh).1 (hx.2 _ hh).2 (hd _ hn)
  exact ⟨h₂,h₁,hn⟩

end Profile
end Hilbert16.Flags.Layout
