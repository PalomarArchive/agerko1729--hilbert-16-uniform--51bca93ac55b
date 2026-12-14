module

public import Hilbert16.Flags.ArcFollow
public import Hilbert16.Flags.TrialDiscs

@[expose] public section

/-! A bound on the formal ordinary speed controls actual
displacements uniformly throughout each search disc. -/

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


def speed (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (i : Fin (n+1))
    (v : Y) (x : X) (j : ι) := (P.motion L bg v).row i.val j x

variable {C : ℝ} {d : ℂ}

theorem bounded_speed (h : Following H bg c Z (fun _ => d) (P.motion L bg v) d)
    (hd : ‖d‖ = 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in e,‖P.speed L bg i v (uncurry γ x)‖ ≤ C) :
    ∀ᶠ x in e,‖Response.velocity γ d x‖ ≤ C+1 := by
  have he := eventually_all.mpr fun j => h.projection j 1 0 (by norm_num)
  filter_upwards [he,hb] with x he hb
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j => ?_
  let y := P.speed L bg i v (uncurry γ x) j
  have h₁ : ‖Response.velocity γ d x j - d*y‖ ≤ 1 := by
    simpa only [neg_zero,zero_mul,Real.exp_zero,Pi.sub_apply,Pi.mul_apply,velocities,comp_apply,y,speed] using he j
  have h₂ : ‖d*y‖ ≤ C := by
    rw [norm_mul,hd,one_mul]
    exact (norm_le_pi_norm _ j).trans hb
  linarith [norm_sub_norm_le (Response.velocity γ d x j) (d*y)]

theorem column_bound (T : ℂ →L[ℝ] Y) (ha : ‖T 1‖ ≤ C) (hb : ‖T Complex.I‖ ≤ C) : ‖T‖ ≤ 2*C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans ha
  refine T.opNorm_le_bound (by positivity) fun z => ?_
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul (Complex.abs_re_le_norm z) ha (norm_nonneg _) (norm_nonneg z),
    mul_le_mul (Complex.abs_im_le_norm z) hb (norm_nonneg _) (norm_nonneg z)]

theorem Captured.lipschitz (hr : P.Captured L bg i v a Ωd) (hp : P.Healthy bg H₀)
    (h : Active H₀ bg c) (hg : P.Guarded L bg i 𝒚 t Ωd)
    (hC : 0 ≤ C) (hb : ∀ᶠ x in Ωd,‖P.speed L bg i v (𝒚 x)‖ ≤ C) :
    ∀ᶠ x in μ,∀ w z,‖w‖ ≤ R x → ‖z‖ ≤ R x → ‖(Γ x z).2-(Γ x w).2‖ ≤ 2*(C+1)*‖z-w‖ := by
  have hv := hr.follows hp h hg H₀.masks.phase_large H₀.masks.surplus H₀.masks.affordable
  have h₁ := bounded_speed (hv 1) norm_one hC hb
  have h₂ := bounded_speed (hv Complex.I) Complex.norm_I hC hb
  filter_upwards [discs.every.mp ((hr.slide hp).smooth.and (h₁.and h₂))] with x hx w z hw hz
  have he (w : ℂ) (hw : w ∈ Metric.closedBall 0 (R x)) := hx w (mem_closedBall_zero_iff.mp hw)
  exact (convex_closedBall (0:ℂ) (R x)).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (he t ht).1) (fun t ht => column_bound _ (he t ht).2.1 (he t ht).2.2)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)

end Profile
end Hilbert16.Flags.Layout
