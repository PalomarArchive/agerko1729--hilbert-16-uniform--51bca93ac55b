module

public import Hilbert16.Flags.Segment.Capture

@[expose] public section

/-! The same widened test controls all positive step exponents. -/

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

def span (u : β → ℝ) (a : ℝ) (x : β × ℝ) := x.2 * QuotientEstimate.step u a x.1
def travel (u : β → ℝ) (a : ℝ) (x : β × ℝ) : β × ℂ := (x.1,span u a x)

lemma travel_rate {u : β → ℝ} (hu : Tendsto u m atTop) (a : ℝ) :
    Rate (map (travel u a) (zone m)) (u ∘ Prod.fst) a Prod.snd := by
  intro b hb
  change ∀ᶠ x in zone m,‖(span u a x:ℂ)‖ ≤ Real.exp (-b*u x.1)
  apply eventually_prod_principal_iff.mpr
  filter_upwards [precise hu a b hb] with x hx t ht
  exact (show ‖(span u a (x,t):ℂ)‖ ≤ ‖(QuotientEstimate.step u a x:ℂ)‖ by
    simp only [span,Complex.norm_real,norm_mul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx

structure Reach (P : L.TargetFamily m B (Y:=ι → ℂ)) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (v : ι → ℂ) (d : ℕ) (p : ℝ) (i : Fin (n+1)) (side : Bool) (a : ℝ) : Prop where
  high : Tendsto (height i ∘ P.point) (P.border p i side) atTop
  go : Tendsto (travel (height i ∘ P.point) a) (zone (P.border p i side)) ((P.lens bg v d).border p i side)
  step : Tendsto (span (height i ∘ P.point) a) (zone (P.border p i side)) (𝓝 0)
  full : ∀ᶠ x in zone (P.border p i side),P.clip v d (travel (height i ∘ P.point) a x) = span (height i ∘ P.point) a x
  high' : Tendsto (fun x => height i ((P.lens bg v d).point (travel (height i ∘ P.point) a x)) -
    height i (P.point x.1)) (zone (P.border p i side)) (𝓝 0)

theorem TargetJets.reaches [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
    (hp : 2 ≤ p) (ha : 0 < a) : P.Reach bg v d p i side a := by
  have he : Tendsto Prod.fst (map (travel U a) (zone ℬ)) ℬ := by
    rw [tendsto_map'_iff];exact tendsto_fst
  have hu := (h.overlap ht hg hs hp i side).large i le_rfl
  have hv := travel_rate hu a
  have hm := h.shortMove (v:=v) ht hg hs hp he ha hv
  refine ⟨hu,hm.captured,?_,?_,?_⟩
  · have hh := ((Complex.continuous_re.tendsto 0).comp (hv.vanishesAt (hu.comp he) ha)).comp tendsto_map
    exact hh
  · obtain ⟨h₁,h₂⟩ := h.border_height ht hg hs hp i side
    exact P.unclipped v d (hu.comp he) ha hv (fun _ ht => he.eventually (h₁ _ ht)) (he.eventually h₂)
  exact ((Complex.continuous_re.tendsto 0).comp (hm.gap _ le_rfl)).comp tendsto_map

variable (r : P.Reach bg v d p i side a) {X : Type} [NormedAddCommGroup X] {F : β × ℂ → X}

include r in
theorem Reach.rate (hf : Rate 𝒲 V b F) :
    Rate (zone ℬ) (U ∘ Prod.fst) b (F ∘ travel U a) := by
  intro c hc
  obtain ⟨e,he,he'⟩ := exists_between hc
  have hu : Tendsto (U ∘ Prod.fst) (zone ℬ) atTop := r.high.comp tendsto_fst
  have hh := r.high'.const_mul (-e)
  rw [mul_zero] at hh
  filter_upwards [r.go.eventually (hf e he'),hh.eventually_le_const one_pos,
    (hu.const_mul_atTop (sub_pos.mpr he)).eventually_ge_atTop 1] with x hx hg hu
  refine hx.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [comp_apply] at *
  linarith only [hg,hu]

end Hilbert16.Flags.Layout.TargetFamily
