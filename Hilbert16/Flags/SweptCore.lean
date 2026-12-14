module

public import Hilbert16.Flags.TrialRobust

@[expose] public section

/-! Complex transverse trials remain in the staged cores
for every corrected ordinary target within the Taylor error. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify

theorem Gaussian.Request.Receding.target_limit {β ι : Type} [Fintype ι] {m : Filter β} {d : ℕ}
    {Q : β → Gaussian.Request ι d} {C : ℝ} {y : ι → ℝ} (ht : Gaussian.Request.Receding Q y C m) :
    Tendsto (fun x => (Q x).target) m (𝓝 (lift y)) := by
  intro s hs
  change ∀ᶠ x in m,(Q x).target ∈ s
  filter_upwards [ht.in_strip hs,ht.accurate,ht.height.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x huv hx hh
  rw [← (Q x).hits y 1 one_ne_zero hx]
  exact huv _ hh

namespace Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C R : ℝ} {r : β → ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h ht hg hr

lemma TargetJets.sweep_cost (hi : L.dep i) :
    (fun p => (P.sweep bg w r).background p i (P.place p.1) - P.background p.1 i (P.place p.1))
      =O[discs m r] (fun p => |(P.place p.1).im|^(d+3)) := by
  obtain ⟨K,J,hj,hK⟩ := ((hg _ hi).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hu := h.sweep w hr
  have hp := ht.target_limit.congr' h.target
  have hv := (ht.sweep w hr).target_limit.congr' hu.target
  refine IsBigO.of_bound (K*(R*‖w‖)) ?_
  filter_upwards [discs.base.eventually (hp.eventually hj),hv.eventually hj,
    discs.base.eventually h.reach,hu.reach,discs.base.eventually hr,discs.base.eventually h.place,discs.width]
    with p hp hv ha hb hr he hw
  have hq := hK.dist_le_mul _ hv _ hp
  simp only [dist_eq_norm] at hq
  rw [ha.target _ hi,hb.target _ hi] at hq
  change ‖(P.sweep bg w r).background p i (P.place p.1)-P.background p.1 i (P.place p.1)‖ ≤
    K*‖P.ord p.1+p.2 • w-P.ord p.1‖ at hq
  rw [add_sub_cancel_left,norm_smul] at hq
  rw [he] at hr
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine hq.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw.trans hr) (norm_nonneg _)) K.coe_nonneg).trans_eq ?_)
  ring

variable [l.NeBot]
include hs

theorem TargetJets.sweep_preserves {t ε : ℝ} (hp : 0 ≤ t) (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ p in discs m r,P.place p.1 ∈ L.targetCore (P.anchor p.1) ((P.sweep bg w r).background p) B i t := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  have hw := hc.mono fun _ hh => hh.1.2.1
  have hf := S.forward_bounds hw
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hd := (hf.height_loss hw hz d).comp (discs.base (r := r))
  refine (hf.reindex (discs.base (r := r))).robust (U := P.sweep bg w r)
    (δ := fun p => |(P.place p.1).im|^(d+3)) rfl rfl ?_ ?_ hd hp he (discs.base.eventually hc)
  · exact .of_forall fun p => congrFun (P.sweep_rate bg w r p i) _
  exact fun j hj => h.sweep_cost ht hg w hr hj

theorem TargetJets.trial_buffer {ε : ℝ} (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) (1+ε)) :
    Tendsto (L.trialSweep bg w P.point) (discs m r) (L.interiorFilter bg (lift y)) :=
  h.trial_core ht hg hs w hr (h.sweep_preserves ht hg hs w hr zero_le_one he hc)

end Layout.TargetFamily
end Hilbert16.Flags

