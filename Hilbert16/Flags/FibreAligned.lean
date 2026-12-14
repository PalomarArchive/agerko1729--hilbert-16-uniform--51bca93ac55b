module

public import Hilbert16.Flags.FibreLanding

@[expose] public section

/-! Displacing the trial by a high-order error while retaining
the two initial real jets preserves the side comparisons. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => re ∘ z
local notation "w" => TargetFamily.ord X
local notation "ψ" => interpolant y X φ d
local notation "χ" => state g (fun _ => a) ψ
local notation "Q" => (fun x => request d (φ x) (z x) (w x))

variable {η : γ→ℂ→ι→ℂ} {C : ℝ}


def aligned (X : L.TargetFamily μ B («Y»:=Y)) (bg : Fin (n+1)→Y→ℂ) (η : γ→ℂ→Y) :
    L.TargetFamily μ B («Y»:=Y) :=
  {X with background := Deck.background bg η,ord := fun x => η x (X.place x)}

variable (h : P.Landing bg y X φ d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
include h hg
local notation "U" => aligned X bg η
lemma Landing.align {ξ : γ→ℂ→ι→ℂ} (he : ∀ᶠ x in μ,η x ∘ ofReal =ᶠ[𝓝 (u x)] ξ x ∘ ofReal)
    (hc : ∀ᶠ x in μ,Contact d (ξ x) (φ x) (u x)) (hk : 1≤d) :
    ∀ᶠ x in μ,(U).Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)) := by
  have hs := ArcCenters.near_background hg h.seed.value
  filter_upwards [he,hc,h.seed.regular,hs] with x he hc hr hs
  have h₀ : lift (Q x).center = φ x (u x) := hr.2.self_of_nhds
  have h₁ : lift ((Q x).jets 0) = deriv (φ x) (u x:ℂ) := by
    change lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hr.1 hr.2,iteratedDeriv_one]
    rfl
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrArg (bg j) (he.self_of_nhds.trans hc.base)).symm,fun j hj => ?_⟩
  have hd : HasDerivAt (ξ x) (deriv (φ x) (u x:ℂ)) (u x:ℂ) := by
    have hh := hc.agrees 1 hk
    rw [iteratedDeriv_one,iteratedDeriv_one] at hh
    rw [← hh];exact hc.left.differentiableAt.hasDerivAt
  have hh : HasFDerivAt (bg j) (fderiv ℂ (bg j) (φ x (u x))) (φ x (u x)) := (hs j hj).differentiableAt.hasFDerivAt
  rw [← hc.base] at hh
  have hj := (hh.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc.base] at hj
  exact hj.congr_of_eventuallyEq (he.fun_comp (bg j))

lemma Landing.shifted [l.NeBot] {ξ : γ→ℂ→ι→ℂ} (he : ∀ᶠ x in μ,η x ∘ ofReal =ᶠ[𝓝 (u x)] ξ x ∘ ofReal)
    (hc : ∀ᶠ x in μ,Contact d (ξ x) (φ x) (u x)) (hd : r+2 ≤ d)
    (ht : ∀ᶠ x in μ,‖η x (z x)-predict r (ξ x) (z x)‖ ≤ C*|(z x).im|^(r+3)) : X.Shift U r := by
  obtain ⟨C₀,hC₀⟩ := h.seed.recedes
  refine h.target.compare_shift («U»:=U) hC₀ hg rfl rfl (h.align hg he hc (by omega)) r ?_
  obtain ⟨c,hu⟩ := (h.seed.lower (by omega : r ≤ d)).accurate
  refine IsBigO.of_bound (C+c) ?_
  filter_upwards [hu,hc,ht] with x hu hc ht
  change ‖η x (z x) - w x‖ ≤ (C+c)*‖|(z x).im|^(r+3)‖
  rw [Real.norm_of_nonneg (by positivity),add_mul]
  have hs := dist_triangle (η x (z x)) (predict r (φ x) (z x)) (w x)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (predict r (φ x) (z x))] at hs
  rw [hc.forecast hd] at ht
  exact hs.trans (add_le_add ht hu)

end Hilbert16.Flags.Layout.Profile



