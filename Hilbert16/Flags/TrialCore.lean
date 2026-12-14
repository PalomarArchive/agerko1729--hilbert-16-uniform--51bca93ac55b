module

public import Hilbert16.Flags.TrialTargets
public import Hilbert16.Transfer.Annular.Radius

@[expose] public section

/-! Interpolation with a free complex increment is valid
throughout a central sector and on any larger test core
where the phase margin is preserved. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C R : ℝ} {r : β → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  [l.NeBot]
include h ht hg hs

theorem TargetJets.narrow {i : Fin (n+1)}
    (hw : ∀ᶠ x in m,|(P.place x).im| * L.rate (P.anchor x) (P.background x) i (P.place x).re < 1/4) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i 1 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨S⟩ := h.attains ht hg hs (Metric.closedBall_mem_nhds (lift y) one_pos)
  obtain ⟨_,⟨T⟩⟩ := (S.tested (isCompact_closedBall _ _) Subset.rfl 0 (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩).exists
  filter_upwards [T.same,T.stage,hw,P.lower] with x hx ht hw hl
  let D := T.family.D x
  have hu := (T.family.back 0 x).le.trans ht
  have hc : D.breadth i (P.place x) < 1/4 := by
    rw [TestPath.breadth,hx.2.1.rates D hu,hx.1]
    exact hw
  have hv := (hx.2.1.core D hu i ⟨one_pos,le_rfl⟩).mp (D.small_core hu hc)
  rw [hx.1] at hv
  exact ⟨⟨hl,hv.1.2⟩,hv.2⟩

variable (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include hr

theorem TargetJets.trial_core
    (hc : ∀ᶠ p in discs m r,P.place p.1 ∈ L.targetCore (P.anchor p.1) ((P.sweep bg w r).background p) B (Fin.last n) 1) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) := by
  rcases (discs m r).eq_or_neBot with hd|hd
  · simp [hd]
  exact ((h.sweep w hr).interior (ht.sweep w hr) hg hs hc).congr' (h.sweep_point w hr)

theorem TargetJets.trial_narrow
    (hw : ∀ᶠ x in m,|(P.place x).im| * L.rate (P.anchor x) (P.background x) (Fin.last n) (P.place x).re < 1/4) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) := by
  refine h.trial_core ht hg hs w hr ((h.sweep w hr).narrow (ht.sweep w hr) hg hs ?_)
  filter_upwards [discs.base.eventually hw] with p hp
  change |(P.place p.1).im| * L.rate (P.anchor p.1) ((P.sweep bg w r).background p) (Fin.last n) (P.place p.1).re < 1/4
  rw [P.sweep_rate]
  exact hp

end Hilbert16.Flags.Layout.TargetFamily



