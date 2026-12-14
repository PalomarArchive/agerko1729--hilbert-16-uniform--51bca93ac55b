module

public import Hilbert16.Flags.SeamState

@[expose] public section

/-! Gaussian pilots recede uniformly on the strip and recover
their ordinary limit on each individual horizontal ray. -/

noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify Layout.Deck
variable {α β ι : Type} [Fintype ι] {d n : ℕ} (q : Request ι d) (y : ι→ℝ)

omit [Fintype ι] in
lemma path_real (u : ℝ) : lift (retract (q.path y 1 0 u)) = q.path y 1 0 u := by
  have h := q.symmetric y 1 0 (u:ℂ)
  rw [conj_ofReal] at h
  exact funext fun i => conj_eq_iff_re.mp (congrFun h.symm i)

lemma path_regular (u : ℝ) : AnalyticAt ℂ (q.path y 1 0) (u:ℂ) ∧
    ∀ᶠ w:ℝ in 𝓝 u,lift (retract (q.path y 1 0 w))=q.path y 1 0 w :=
  ⟨q.analytic y 1 0 _,.of_forall (q.path_real y)⟩

omit [Fintype ι] in
lemma path_returns (k : ℕ) :
    Tendsto (fun u:ℝ => q.path y 1 k u) atTop (𝓝 (if k=0 then lift y else 0)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [path,scalar,Data.base,ite_apply,Complexify.lift,Pi.zero_apply] using
    (q.scalar y 1 i).returns k one_pos one_pos

theorem rayJets (N : ℕ) : RayJets y (q.path y 1 0) N := by
  refine ⟨.of_forall (q.path_regular y),by simpa using q.path_returns y 0,fun k hk _ => ?_⟩
  simpa only [complexJet,ite_eq_right hk.ne'] using q.path_returns y k

variable {y} {Q : β→Request ι d} {m : Filter β} {C : ℝ} (h : Receding Q y C m)
include h
theorem Receding.seamJets (B : ℝ) : SeamJets m B y (fun x => (Q x).path y 1 0) := by
  have hs (k : ℕ) : Tendsto (fun x : β × ℂ => (Q x.1).path y 1 k x.2.re)
      (late m B) (𝓝 (if k=0 then lift y else 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [late.far.eventually (h.uniform k he)] with x hx
    rw [dist_eq_norm]
    exact hx _ (by simp)
  refine ⟨.of_forall fun x => (Q x.1).path_regular y x.2.re,by simpa using hs 0,fun k hk => ?_⟩
  simpa only [complexJet,ite_eq_right hk.ne'] using hs k

variable {l : Filter α} {f : Frame α} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving m A B U p drift) {P : (ι→ℂ)→ℂ}

lemma Receding.pilot (hp : AnalyticAt ℂ P (lift y)) :
    T.Pilot (fun x => P ((Q x.1).path y 1 0 x.2)) (P (lift y)) := by
  refine ⟨1,⟨one_pos,le_rfl⟩,fun ε he => ?_⟩
  have ht := hp.continuousAt.tendsto.eventually (closedBall_mem_nhds (P (lift y)) he)
  filter_upwards [(T.anchor _ _).eventually (h.in_strip (hp.eventually_analyticAt.and ht))]
    with x hx w hw
  have hz : |w.im| ≤ 1 := by
    simpa using (abs_im_le_norm (w-(x.2.re:ℂ))).trans
      (show ‖w-(x.2.re:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hw)
  obtain ⟨ha,hb⟩ := hx w hz
  exact ⟨ha.comp ((Q x.1).analytic y 1 0 w),by simpa only [mem_closedBall,dist_eq_norm] using hb⟩
end Hilbert16.Flags.Gaussian.Request


