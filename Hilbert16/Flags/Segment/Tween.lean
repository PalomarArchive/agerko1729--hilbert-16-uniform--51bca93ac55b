module

public import Hilbert16.Flags.Segment.Lens
public import Hilbert16.Flags.Segment.Overlap
public import Hilbert16.Flags.Segment.Displacement
public import Hilbert16.Flags.Segment.Angle

@[expose] public section

/-! Estimates on a sufficiently short segment at either edge. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable {q : Filter (β × ℂ)} {v : ι → ℂ} {side : Bool} {a : ℝ}
local notation "W" => P.lens bg v d
local notation "U" => (height i ∘ P.point ∘ Prod.fst)

structure ShortMove (P : L.TargetFamily m B (Y:=ι → ℂ)) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (v : ι → ℂ) (d : ℕ) (p : ℝ) (i : Fin (n+1)) (side : Bool) (q : Filter (β × ℂ)) : Prop where
  base : Tendsto Prod.fst q (P.border p i side)
  large : ∀ j ≤ i,Tendsto (height j ∘ P.point ∘ Prod.fst) q atTop
  point : (P.lens bg v d).point =ᶠ[q] fun w => L.trialPoint bg v (P.point w.1) w.2
  gap : ∀ j ≤ i,Tendsto (fun w => ((P.lens bg v d).point w).1 j - (P.point w.1).1 j) q (𝓝 0)
  turn : ∀ᶠ w in q,‖(P.lens bg v d).path i w - P.path i w.1‖*‖(P.point w.1).1 i‖ ≤ 1/10
  buffer : Tendsto (fun w => correction p ((P.lens bg v d).path i w)-correction p (P.path i w.1)) q (𝓝 0)

theorem TargetJets.shortMove [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
    (hp : 2 ≤ p) (he : Tendsto Prod.fst q (P.border p i side)) (ha : 0 < a) (hv : Rate q U a Prod.snd) :
    P.ShortMove bg v d p i side q := by
  have hm := (h.overlap ht hg hs hp i side).pull he
  have hu := hm.large i le_rfl
  have hq : q ≤ expanded m := map_le_iff_le_comap.mp (he.mono_right (P.border_le ..))
  obtain ⟨h₁,h₂⟩ := h.border_height ht hg hs hp i side
  have hc := P.unclipped v d hu ha hv (fun _ ht => he.eventually (h₁ _ ht)) (he.eventually h₂)
  obtain ⟨h',_,hw⟩ := h.lens v ht
  have hD := h.displaced tendsto_comap v (P.clip v d) h' hg (ht.target_limit.congr' h.target)
    hq hu ha (hv.congr hc.symm) hm.slow
  have hs := (hD _ le_rfl).1
  have hZ := hm.slow _ le_rfl
  refine ⟨he,hm.large,?_,fun j hj => (hD j hj).2.vanishesAt hu ha,?_,
    correction_limit hu ha (by linarith) hu hs hZ⟩
  · filter_upwards [hw.filter_mono hq,hc] with z hz hc
    rw [hz,hc]
  exact (turn_estimate hu ha hs hZ).eventually_le_const (by norm_num)

lemma lens_rate (w : β × ℂ) : (W).speed i w = P.speed i w.1 :=
  P.slide_rate bg tendsto_comap v (P.clip v d) w i _

lemma ShortMove.angle (h : P.ShortMove bg v d p i side q) :
    ∀ᶠ z in q,|(P.path i z.1).im| ≤ Real.pi/2 →
      |((W).path i z).im| ≤ Real.pi/2 ∧ |(W).margin i z - P.margin i z.1| ≤ |P.margin i z.1|/10 := by
  filter_upwards [h.turn,(h.large _ le_rfl).eventually_ge_atTop 1] with z ht hz ha
  obtain ⟨hh,hc⟩ := relative_turn ha hz ht
  refine ⟨hh,?_⟩
  change |(W).speed i z * Real.cos ((W).path i z).im-P.speed i z.1 * Real.cos (P.path i z.1).im| ≤
    |P.speed i z.1 * Real.cos (P.path i z.1).im|/10
  rw [lens_rate,← mul_sub,abs_mul,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))) (abs_nonneg _)

end Hilbert16.Flags.Layout.TargetFamily
