module

public import Hilbert16.Flags.RecedingRequest
public import Hilbert16.Flags.TestReach

@[expose] public section

/-! Application of the jet interpolants to a trial family
under locally analytic real-symmetric backgrounds. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}

structure TargetJets (P : L.TargetFamily m B (Y := ι → ℂ))
    (bg : Fin (n+1) → (ι → ℂ) → ℂ) (Q : β → Gaussian.Request ι d) : Prop where
  pos : 0 < d
  place : ∀ᶠ x in m,(Q x).place = P.place x
  target : ∀ᶠ x in m,(Q x).target = P.ord x
  reach : ∀ᶠ x in m,P.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))

namespace TargetJets
variable (h : P.TargetJets bg Q)

include h in
lemma matched {c : ℝ} (hc : c ≠ 0) (ha : ∀ᶠ x in m,(Q x).close C)
    (hb : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center)) :
    ∀ᶠ x in m,L.Matches (fun i => bg i ∘ (Q x).path y c 0) (P.background x) (P.place x) ∧
      (Q x).path y c 0 (P.place x) = P.ord x := by
  filter_upwards [h.place,h.target,h.reach,ha,hb] with x hp ht hr ha hb
  have hu : (Q x).path y c 0 (P.place x) = P.ord x := by rw [← hp,← ht]; exact (Q x).hits y c hc ha
  refine ⟨hr.matches hb hu ?_ ?_,hu⟩
  · rw [← hp];exact (Q x).first _ _
  rw [← hp];exact (Q x).speed _ _ hc h.pos

variable (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include ht hg hs

lemma control :
    ∃ M,∀ᶠ x in m,∀ A,L.Holo A M (fun i => bg i ∘ (Q x).path y 1 0) := by
  obtain ⟨M,hM⟩ := (finite_range (fun i => ‖bg i (lift y)‖+‖fderiv ℂ (bg i) (lift y)‖+1)).bddAbove
  have hf : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → AnalyticAt ℂ (bg i) w ∧
      ‖bg i w‖ ≤ M ∧ ‖fderiv ℂ (bg i) w‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · have ha := hg i hi
      have hu := hM (mem_range_self i)
      have hv : ‖bg i (lift y)‖ < M := by linarith [norm_nonneg (fderiv ℂ (bg i) (lift y))]
      have hw : ‖fderiv ℂ (bg i) (lift y)‖ < M := by linarith [norm_nonneg (bg i (lift y))]
      filter_upwards [ha.eventually_analyticAt,ha.continuousAt.tendsto.norm.eventually_le_const hv,
        ha.fderiv.continuousAt.tendsto.norm.eventually_le_const hw] with w ha hu hv _ using ⟨ha,hu,hv⟩
    exact .of_forall fun _ hj => (hi hj).elim
  refine ⟨M,?_⟩
  filter_upwards [ht.in_strip hs,ht.in_strip hf,ht.bounded_speed] with x hs hf hp A
  refine ⟨fun z hz i hi => (hf z hz.2.le i hi).1.comp ((Q x).analytic _ _ _ z),?_,
    fun z hz i hi => (hf z hz.2.le i hi).2.1,?_⟩
  · intro z hz i hi
    simp only [comp_apply,(Q x).symmetric]
    exact hs z hz.2.le i hi
  intro z hz i hi
  have hd := ((hf z hz.2.le i hi).1.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((Q x).deriv y 1 0 z)).deriv
  rw [hd]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hp z hz.2.le))).trans (hf z hz.2.le i hi).2.2

include h in
theorem attains_line (hk : K ∈ 𝓝 (lift y)) :
    ∃ S : P.Attains bg K,S.line = fun x => (Q x.1).path y 1 0 x.2 := by
  obtain ⟨M,hM⟩ := control ht hg hs
  have ha : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp ht.value).eventually (hg i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  have hr : ∀ᶠ x in m,∀ i,L.dep i → ∀ t : ℝ,(bg i ((Q x).path y 1 0 t)).im = 0 :=
    hM.mono fun _ hh i hi t => (hh (-t)).real (real_mem_window (by linarith)) i hi
  let S : P.CompactTests bg K :=
    ⟨fun x => (Q x).path y 1 0,fun x z => (Q x).analytic _ _ _ z,hr,⟨M,hM⟩,⟨1,one_pos,ht.in_strip hk⟩,
      h.matched one_ne_zero ht.accurate ha⟩
  exact ⟨S.attains,rfl⟩

include h in
theorem attains (hk : K ∈ 𝓝 (lift y)) : Nonempty (P.Attains bg K) :=
  let ⟨S,_⟩ := h.attains_line ht hg hs hk
  ⟨S⟩

include h in
theorem interior [l.NeBot] [m.NeBot]
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1) :
    Tendsto P.point m (L.interiorFilter bg (lift y)) := by
  refine TargetFamily.interior (fun J hJ => ?_) hc
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hJ
  exact ⟨_,(Metric.closedBall_subset_ball (half_lt_self he)).trans hε,
    isCompact_closedBall _ _,h.attains ht hg hs (Metric.closedBall_mem_nhds _ (half_pos he))⟩

end TargetJets
end Hilbert16.Flags.Layout.TargetFamily


