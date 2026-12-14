module

public import Hilbert16.Flags.SeamRequest
public import Hilbert16.Flags.Variations.RayInput

@[expose] public section

/-! The independent pilot stays exact. Only the displacement
within the solved ordinary directions is interpolated. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ}
local notation "Y" => (ι→ℂ)
open Profile Response Metric

def restored (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → Y) : L.Deck m ι :=
  ⟨a,ha,fun x => predict d (φ x),fun i x => P.rayRow L bg i (a x) (predictFrom k (φ x) (ψ x))⟩

structure PilotTrace (P : Profile n ι) (m : Filter β) (B : ℝ) (φ ψ : β → ℂ → Y) : Prop where
  disc : ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in late m B,
    ∀ z ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (ψ x.1) z ∧ ‖ψ x.1 z‖ ≤ K
  real : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (ψ x.1 t)) = ψ x.1 t
  offset : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,φ x.1 t-ψ x.1 t ∈ P.offsets

lemma predict_analytic {φ : ℂ→Y} {z : ℂ} (ha : AnalyticAt ℂ φ z.re) (k : ℕ) :
    AnalyticAt ℝ (predict k φ) z :=
  AnalyticAt.pi fun j => Vertical.analytic _ _ _ (traceAxis.analytic j ha)

namespace PilotTrace
variable (h : PilotTrace P m B φ ψ)
include h

theorem center : ∀ᶠ x in Ω,AnalyticAt ℂ (ψ x.1) x.2.re := by
  obtain ⟨r,hr,_,_,hu⟩ := h.disc
  exact hu.mono fun _ hx => (hx _ (mem_closedBall_self hr.1.le)).1

theorem neighborhood : ∃ r > 0,∃ K,∀ᶠ x in Ω,
    ∀ z ∈ closedBall x.2 r,AnalyticAt ℂ (ψ x.1) z ∧ ‖ψ x.1 z‖ ≤ K := by
  obtain ⟨r,hr,K,_,hu⟩ := h.disc
  have ht := (late.height (m:=m) (B:=B)).abs
  rw [abs_zero] at ht
  refine ⟨r/2,half_pos hr.1,K,?_⟩
  filter_upwards [hu,ht.eventually_le_const (half_pos hr.1)] with x hu ht z hz
  apply hu
  have he : dist x.2 (x.2.re:ℂ) = |x.2.im| := by
    rw [dist_eq_norm,show x.2-(x.2.re:ℂ)=(x.2.im:ℂ)*I by rw [sub_eq_iff_eq_add,add_comm,re_add_im],
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  refine (dist_triangle z x.2 (x.2.re:ℂ)).trans ?_
  rw [he]
  exact (add_le_add hz ht).trans_eq (add_halves _)

theorem regular (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in Ω,AnalyticAt ℝ (predictFrom k (φ x.1) (ψ x.1)) x.2 := by
  obtain ⟨r,hr,_,hu⟩ := h.neighborhood
  filter_upwards [hu,h.center,hf.regular] with x hu hc hf
  exact (hu _ (mem_closedBall_self hr.le)).1.restrictScalars.add
    ((predict_analytic hf.1 k).sub (predict_analytic hc k))

end PilotTrace
end Hilbert16.Flags.Layout.Deck

