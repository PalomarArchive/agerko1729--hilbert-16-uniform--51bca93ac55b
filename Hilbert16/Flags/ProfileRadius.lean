module

public import Hilbert16.Flags.ProfileSearch
public import Hilbert16.Flags.ArcLipschitz

@[expose] public section

/-! Quantitative extension of the uniqueness radius.
The residual at the old graph and the total variation
of its ordinary coordinates control the joint error. -/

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


variable {C : ℝ} {err mov : κ → ℝ}

theorem capture_radius {F : Y →L[ℂ] ℂ}
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ∀ᶠ x in Ωd,P.Capture L bg (i.val+1) (shift v (𝒂 x) x.2) (S₁ x.1))
    (h : Active H₀ bg c) (hg : P.Guarded L bg i 𝒚 t Ωd) (hf : samples L i 𝒚 t bg 𝓕 S Ωd)
    (hw : ∀ᶠ x in Ωd,P.slope L bg v D i (𝒚 x) ∈ W.domain)
    (hC : 0 ≤ C) (hv : ∀ᶠ x in Ωd,‖P.speed L bg i v (𝒚 x)‖ ≤ C)
    (hb : ∀ᶠ x in μ,‖F‖*r₁ x ≤ R x ∧ r₁ x+R x*‖v‖ ≤ S₁ x)
    (hR : ∀ᶠ x in μ,0 ≤ R x)
    (hz : ∀ᶠ x in μ,2*‖A₀ (𝓕 (Γ x 0))‖ ≤ err x ∧ err x ≤ R x)
    (hs : ∀ᶠ x in μ,‖(Γ x 0).2-(a x).2‖ ≤ mov x ∧ mov x + 2*(C+1)*err x < r₁ x) :
    ∀ᶠ x in μ,(P.step v D).Capture L bg (i.val+1) ((𝒖) x) (r₁ x) ∧
      ‖(P.step v D).restore L bg (i.val+1) ((𝒖) x)-(a x).2‖ ≤ mov x + 2*(C+1)*err x := by
  have hc : P.Captured L bg i v a Ωd := hr.mono fun _ h => ⟨_,h⟩
  have hp := hc.healthy h hg
  have ht : ∀ᶠ x in μ,2*‖A₀ (𝓝f x 0)‖ ≤ err x ∧ err x ≤ R x := by
    filter_upwards [discs.every.mp (hc.pivot_reads h hf),hR,hz] with x hh hR hz
    have he : 𝓚 ((𝒖) x,0) = 𝓕 (Γ x 0) := (hh 0 (by simpa using hR)).eq_of_nhds
    rw [he];exact hz
  have hd : ∀ᶠ x in μ,∀ w,‖w‖ ≤ 2*‖A₀ (𝓝f x 0)‖ → ‖(Γ x w).2-(a x).2‖ ≤ mov x + 2*(C+1)*err x := by
    filter_upwards [hc.lipschitz hp h hg hC hv,hR,ht,hs] with x hh hR ht hs w hw
    have he := hw.trans ht.1
    have hu := hh 0 w (by simpa using hR) (he.trans ht.2)
    rw [sub_zero] at hu
    have hk := hu.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hm := dist_triangle (Γ x w).2 (Γ x 0).2 (a x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hm
    linarith only [hm,hs.1,hk]
  have hx := capture_extend hF hr h hg hf hw hb (ht.mono fun _ h => h.1.trans h.2)
    ((hd.and hs).mono fun _ h w hw => (h.1 w hw).trans_lt h.2.2)
  filter_upwards [hx,hd] with x hx hd
  rw [hx.2.1];exact ⟨hx.1,hd _ hx.2.2⟩

end Profile
end Hilbert16.Flags.Layout
