module

public import Hilbert16.Flags.Segment.Regular
public import Hilbert16.Flags.TrialDiscs

@[expose] public section

/-! Short complex translations in any prescribed ordinary
direction preserve the aggregate border filter. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))

include hg hs

theorem sample_translate {a : ℝ} (ha : 0 < a) (v : Y) {S : Set X} (hS : S ∈ ℬ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in ℬ,∀ t : ℂ,‖t‖ ≤ Real.exp (-a*height i w) →
      L.trialPoint bg v w t ∈ S ∧ ∀ j ≤ i,‖coord j (L.trialPoint bg v w t)-coord j w‖ < ε := by
  intro β m _ d B C p P Q h ht hp
  let q := discs (P.border p i side) (fun x => Real.exp (-a*height i (P.point x)))
  have hu := ((h.overlap ht hg hs hp i side).large i le_rfl).comp (show Tendsto Prod.fst q _ from discs.base)
  have hv : Rate q (height i ∘ P.point ∘ Prod.fst) a Prod.snd := by
    intro b hb
    filter_upwards [discs.width,hu.eventually_ge_atTop 0] with x hx hu
    exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.le) hu))
  have hr := h.shortMove (v:=v) ht hg hs hp discs.base ha hv
  let T := P.lens bg v d
  obtain ⟨hT,ht',_⟩ := h.lens v ht
  have hm : Tendsto T.point q ℬ := (hT.arrives_border ht' hp i side).mono_left hr.captured
  have hb : ∀ᶠ x in q,∀ j ≤ i,‖coord j (T.point x)-coord j (P.point x.1)‖ < ε := by
    apply eventually_all.mpr;intro j
    by_cases hj : j ≤ i
    · have ha := (hr.gap j hj).norm
      rw [norm_zero] at ha
      exact (ha.eventually_lt_const he).mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hc : ∀ᶠ x in q,L.trialPoint bg v (P.point x.1) x.2 ∈ S ∧
      ∀ j ≤ i,‖coord j (L.trialPoint bg v (P.point x.1) x.2)-coord j (P.point x.1)‖ < ε := by
    filter_upwards [hm.eventually hS,hb,hr.point] with x hh hb he
    rw [← he];exact ⟨hh,hb⟩
  exact discs.every.mp hc

attribute [local irreducible] sampleBorder

theorem sample_step {w : β → X} (hw : Tendsto w m ℬ) (v : Y) {t : β → ℂ} {a : ℝ} (ha : 0 < a)
    (ht : Rate m (height i ∘ w) a t) :
    Tendsto (fun x => L.trialPoint bg v (w x) (t x)) m ℬ ∧
      ∀ j ≤ i,Tendsto (fun x => coord j (L.trialPoint bg v (w x) (t x))-coord j (w x)) m (𝓝 0) := by
  have hb := ht _ (half_lt_self ha)
  constructor
  · intro S hS
    change ∀ᶠ x in m,L.trialPoint bg v (w x) (t x) ∈ S
    filter_upwards [hw.eventually (sample_translate hg hs (half_pos ha) v hS one_pos),hb] with x hx ht
    exact (hx _ ht).1
  intro j hj
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hw.eventually (sample_translate hg hs (half_pos ha) v univ_mem he),hb] with x hx ht
  rw [dist_zero_right];exact (hx _ ht).2 j hj

end Hilbert16.Flags.Layout



