module

public import Hilbert16.Flags.ProfileCost
public import Hilbert16.Flags.Variations.Gradient

@[expose] public section

/-! True variations of simultaneous roots satisfy every
earlier equation to first order. Their true scalar
Jacobian approaches the projected complex slope. -/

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


variable {d : ℂ}

theorem Guarded.solved_shell (hp : P.Guarded L bg i (uncurry γ) t e) (h : Active H bg c)
    (hg : Sliding L i bg e γ) (hz : Tendsto 𝓦 e atTop)
    (hu : (𝓜).Surplus 𝓦) (hc : CostsAtMost e (𝓜).V 𝓦) (hv : ExpBound e 𝓦 (Response.velocity γ d))
    (hs : ∀ᶠ x in e,∀ᶠ t in 𝓝 x.2,P.solves (i.val+1) (γ x.1 t)) :
    P.OnShell L bg i.val (uncurry γ) hz (fun j x => Response.velocity γ d x j) := by
  refine hp.shell hz hc h ?_
  induction P with
  | empty => trivial
  | step P w D ih =>
    refine ⟨ih hp.1 (hs.mono fun _ hs => hs.mono fun _ h => h.1),?_⟩
    exact hg.on_shell h hp.2.1.choose_spec hz hu hv (hs.mono fun _ hs => hs.mono fun _ h => h.2)

theorem Guarded.follows (hp : P.Guarded L bg i (uncurry γ) t e) (h : Active H bg c)
    (hg : Sliding L i bg e γ) (hz : Tendsto 𝓦 e atTop)
    (hu : (𝓜).Surplus 𝓦) (hc : CostsAtMost e (𝓜).V 𝓦) (hv : ExpBound e 𝓦 (Response.velocity γ d))
    (hs : ∀ᶠ x in e,∀ᶠ t in 𝓝 x.2,P.solves (i.val+1) (γ x.1 t))
    (ho : ∀ᶠ x in e,Response.velocity γ d x - d • v ∈ P.offsets) :
    Following H bg c Z (fun _ => d) (P.motion L bg v) d :=
  hg.follows h hz hu hc hv (hp.solved_shell h hg hz hu hc hv hs) ho

theorem gradient_error (h : ∀ d,Following H bg c Z (fun _ => d) (P.motion L bg v) d)
    (hf : samples L i (uncurry γ) t bg (D.centralBranch (i.val+1)).root S e) :
    Tendsto (fun x => fderiv ℝ ((D.centralBranch (i.val+1)).root ∘ γ x.1) x.2 -
      DiscEstimate.gradient (P.slope L bg v D i (uncurry γ x))) e (𝓝 0) := by
  let A := fun x : κ × ℂ => fderiv ℝ ((D.centralBranch (i.val+1)).root ∘ γ x.1) x.2 -
      DiscEstimate.gradient (P.slope L bg v D i (uncurry γ x))
  have ht (d) : Tendsto (fun x => A x d) e (𝓝 0) := by
    have ha := (h d).defect hf 2
    have hb := Real.tendsto_exp_atBot.comp ((h d).large.const_mul_atTop_of_neg (by norm_num : -(1:ℝ)<0))
    have he := squeeze_zero_norm' (ha 1 (by norm_num)) hb
    refine he.congr' (.of_forall fun x => ?_)
    change _ - d*P.slope L bg v D i (uncurry γ x) = _ - P.slope L bg v D i (uncurry γ x)*d
    rw [mul_comm];rfl
  have he := gradient_of_columns (A:=A) (ht 1) (by simpa only [mul_zero] using ht Complex.I)
  have h₀ : DiscEstimate.gradient 0 = 0 := by ext t;change (0:ℂ)*t = 0;exact zero_mul t
  rw [h₀] at he;exact he

end Profile
end Hilbert16.Flags.Layout
