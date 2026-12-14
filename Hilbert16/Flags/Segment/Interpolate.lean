module

public import Hilbert16.Flags.Segment.Restriction
public import Hilbert16.Flags.Sense

@[expose] public section

/-! Transfer the transition estimates of a coefficient system
to the derivatives of its terms in independent coordinates. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

open QuotientEstimate
variable {v : ι → ℂ} {side : Bool} {a b : ℝ}
local notation "W" => P.lens bg v d
local notation "U" => (height i ∘ P.point)
local notation "V" => (height i ∘ point W)
local notation "ℬ" => P.border p i side
local notation "𝒲" => border W p i side
variable {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
local notation "ℛ" => P.realTrace bg v
local notation "𝒟" => sense L bg (0,v)

theorem first_trace (F : Point n (ι→ℂ) → ℂ) : QuotientEstimate.first (ℛ F) = 𝒟 F ∘ P.point := by
  funext x
  have hh : ℛ F x = fun t : ℝ => F (L.rebuild bg (P.point x + t • (0,v))) := by
    funext t
    have hw : (t:ℂ) • ((0,v):Point n (ι→ℂ)) = t • ((0,v):Point n (ι→ℂ)) := by
      rw [show (t:ℂ) = t • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
    rw [realTrace,trialPoint,hw]
  simp only [QuotientEstimate.first,df,comp_apply,sense,hh]

theorem trace_tail (r : ℝ) : tail S (ℛ F) (fun s => ℛ (G s)) r = ℛ (F - ∑ s ∈ S.cut r,G s) := by
  funext x t
  simp only [tail,realTrace,Pi.sub_apply,Finset.sum_apply]

variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) [l.NeBot] [m.NeBot]
include h ht hg hs hp

theorem TargetJets.differentiate
    (hf : Response.Orders 𝒲 V b 2 (P.clip v d) (P.complexTrace bg v F))
    (hv : ∀ t ∈ S.set,Response.Orders 𝒲 V t 2 (P.clip v d) (P.complexTrace bg v (G t)))
    (he : Support.Transitions (L.sampleBorder y bg i side) (height i) F S G) :
    Support.Transitions ℬ U (𝒟 F ∘ P.point) S (fun s => 𝒟 (G s) ∘ P.point) ∧
    (∀ s ∈ S.set,Rate ℬ U s (𝒟 (G s) ∘ P.point)) := by
  obtain ⟨hw,ht',hw'⟩ := h.lens v ht
  have hu := (h.overlap ht hg hs hp i side).large i le_rfl
  have hw₁ := (hw.overlap ht' hg hs hp i side).large i le_rfl
  have hv' := hw.arrives_border ht' hp i side
  have h₁ (a : ℝ) (ha : 0 < a) : P.Reach bg v d p i side a := h.reaches ht hg hs hp ha
  have h₂ := ((h₁ 1 one_pos).orders hf).stretch_one
  have h₃ := fun t ht => ((h₁ 1 one_pos).orders (hv t ht)).stretch_one
  have h₄ : ∀ t ∈ S.set,Rate ℬ U t (QuotientEstimate.first (ℛ (G t))) := fun t ht => (h₃ t ht).2
  simp only [← first_trace]
  refine ⟨QuotientEstimate.transitions (Z:=coord i ∘ P.point) hu
    h₂.1 (fun t ht => (h₃ t ht).1) h₄ ?_,h₄⟩
  intro c
  obtain ⟨b',hb'⟩ := S.finite.bddBelow
  let e := min b b'
  let a := max 1 (c-e)
  let t := a+c
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left ..)
  have hr := h₁ a ha
  have ht₀ : Response.Orders 𝒲 V e 2 (P.clip v d) (P.complexTrace bg v (F - ∑ s ∈ S.cut t,G s)) := by
    have hj := Response.Orders.sum hw₁ (S.cut t) fun s h =>
      (hv s (Support.mem_cut.mp h).1).weaken ((min_le_right b b').trans (hb' (Support.mem_cut.mp h).1))
    refine ((hf.weaken (min_le_left b b')).sub hw₁ hj).congr (.of_forall fun x => .of_forall fun u => ?_)
    simp only [complexTrace,Pi.sub_apply,Finset.sum_apply]
  have ht₁ := hr.orders ht₀
  obtain ⟨K,hK⟩ := he t
  have ht₂ : Rate 𝒲 V t ((F - ∑ s ∈ S.cut t,G s) ∘ (W).point) :=
    Rate.of_estimate ⟨K,hv'.eventually hK⟩ hw₁
  refine ⟨t,le_add_of_nonneg_left ha.le,a,e,sub_le_iff_le_add.mp (le_max_right ..),?_⟩
  rw [trace_tail]
  exact ⟨ht₁.smooth,hr.stretch ht₂ hw',ht₁.stretch_two⟩

end Hilbert16.Flags.Layout.TargetFamily
