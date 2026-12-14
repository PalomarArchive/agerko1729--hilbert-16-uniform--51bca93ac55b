module

public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! Linearization of an intermediate row across the
entire transverse trial disc. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y w : ι → ℝ} {U : Tree n (ι → ℂ) (n+1)}
  {Q : β → Gaussian.Request ι d} {r : β → ℝ} {x : β} {t : ℂ}
local notation "H" => P.equation bg y w U Q
local notation "G" => P.lowerPath bg y U Q
local notation "S" => P.sweep bg (lift w) r
local notation "Q₁" => Gaussian.Request.sweep Q (lift w)
local notation "G₁" => lowerPath S bg y U Q₁

lemma lower_response (he : (Q x).place = P.place x)
    (hh : AnalyticAt ℂ (H x) (↑(P.place x).re,0)) (N : ℕ) :
    poly (G₁ (x,t)) (P.place x).re N (P.place x)-poly (G x) (P.place x).re N (P.place x) =
      poly (Gaussian.response (H x) (P.place x) t (d+1)) (P.place x).re N (P.place x) := by
  let a := ((P.place x).re:ℂ)
  let g := Gaussian.amend 0 (d+1) (P.place x).re (Gaussian.weights (d+1) ((P.place x).im,t))
  have hv : g a = 0 := Gaussian.amend_zero (by omega) _ _
  have h₁ : G₁ (x,t) = fun z => H x (z,g z) := by
    funext z;unfold lowerPath onPath
    rw [Gaussian.Request.path_shift,he]
    rfl
  have h₂ : G x = fun z => H x (z,0) := by funext z;simp [equation,lowerPath,onPath]
  have ha : AnalyticAt ℂ (G₁ (x,t)) a := by
    rw [h₁]
    have h : AnalyticAt ℂ g a := Gaussian.amend_analytic _ _ _ _ _
    exact hh.comp_of_eq (analyticAt_id.prod h) (by simp [hv,a])
  have hb : AnalyticAt ℂ (G x) a := by rw [h₂];exact hh.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  rw [← poly_sub ha hb,h₁,h₂]
  rfl

variable {V : Tree n (ι → ℂ) (n+1)} {R : ℝ} {c : ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.RowPivot y bg w U V c A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (i : Fin (n+1))
  (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h ht hg hs hp h₂ hd hr

theorem TargetJets.linearizes (hfar : Tendsto P.anchor m l) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (fun x => U.centerRow i (L.trialSweep bg (lift w) P.point x)-U.centerRow i (P.point x.1)-x.2*c)
        =o[discs (P.part A p i δ) r] (P.discSize (d+3) ∘ Prod.fst) := by
  have ha := TestedSpans.residual hp.row hp.value.analytic_center h ht h₂ i hp.base
  have he := TestedSpans.residual hp.row hp.value.analytic_center (h.sweep (lift w) hr) (ht.sweep _ hr)
    (h₂.trans (lt_add_one p).le) i hp.base
  obtain ⟨ε,hε,hS⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and he).exists
  filter_upwards [ha,h.slice_control ht hfar hg hs hp h₂ i,TestPath.small_parameters (half_pos hε)] with δ ha hh hδ
  let e := P.part A p i δ
  let s := discs e r
  have h₀ : Tendsto Prod.fst s e := discs.base
  have h₁ : Tendsto Prod.fst s m := h₀.mono_right part_le
  have hm : s ≤ (S).part A (p+1) i ε :=
    h.part_discs ht hg hs (lift w) hr hp.outer.pos h₂ (lt_add_one p) hd hδ.1.le (hδ.2.trans_lt (half_lt_self hε))
  have hx := (h₁.eventually h.place)
  have hz : Tendsto (im ∘ P.place ∘ Prod.fst) s (𝓝 0) :=
    (ht.height.comp h₁).congr' (hx.mono fun _ h => congrArg im h)
  have hw : ∀ᶠ x in s,‖x.2‖ ≤ R*|(P.place x.1).im|^(d+3) := by
    filter_upwards [hx,h₁.eventually hr,discs.width] with x hx hr hw
    rw [hx] at hr
    exact hw.trans hr
  have hu := Gaussian.response_linear (Q := H ∘ Prod.fst) (T := Prod.snd) (show 2 ≤ d+1 by have := h.pos;omega)
    hz hw (h₀.eventually hh.regular) (hh.unit.comp h₀) (hh.mixed.comp h₀)
  have hs := (((hS (d+3)).mono hm).sub ((ha (d+3)).comp_tendsto h₀)).add hu
  refine hs.congr' ?_ .rfl
  filter_upwards [hx,h₀.eventually hh.regular,(h.sweep_point (lift w) hr).filter_mono (discs.mono_base part_le)] with x hx ha hs
  obtain ⟨x,t⟩ := x
  change U.centerRow i ((S).point (x,t))-poly (G₁ (x,t)) (P.place x).re (d+3) (P.place x) -
    (U.centerRow i (P.point x)-poly (G x) (P.place x).re (d+3) (P.place x)) +
      (poly (Gaussian.response (H x) (P.place x) t (d+1)) (P.place x).re (d+3) (P.place x)-t*c) = _
  rw [← lower_response (r := r) hx ha,hs]
  ring

end Hilbert16.Flags.Layout.TargetFamily
