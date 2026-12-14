module

public import Hilbert16.Flags.CoreValue

@[expose] public section

/-! Holomorphic solutions of a normalized pivot on the staged cores.
This statement concerns the actual implicit branch and its limiting germ. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : ℂ)
  (F : Point n (Y × ℂ) → ℂ) (g : Y × ℂ → ℂ)

structure CoreSolution where
  value : Point n Y → ℂ
  center : Y → ℂ
  radius : ℝ
  pos : 0 < radius
  base : center y = b
  admitted : L.CoreValue bg y value center
  solves : ∀ᶠ u in 𝓝 y, ∀ᶠ w in L.interiorFilter bg u, Simple b radius (coreTrace F w) (value w)
  central : ∀ᶠ u in 𝓝 y, Simple b radius (fun t => g (u,t)) (center u)

variable {L bg y b F g}

lemma CoreValue.at_base {F : Point n Y → ℂ} {g : Y → ℂ} (h : L.CoreValue bg y F g) : L.CoreLimit bg y F g :=
  (show ∀ᶠ t in 𝓝 y,L.CoreLimit bg t F g from h).self_of_nhds

theorem CoreValue.solve (h : L.CoreValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun t => g (y,t)) b ≠ 0) : Nonempty (L.CoreSolution bg y b F g) := by
  let P := fun u t => L.CoreLimit (liftBG bg ℂ) (u,t) F g
  obtain ⟨R,hR,hj⟩ := near_disc h
  have ha : ∀ᶠ u in 𝓝 y, ∀ t ∈ closedBall b R, P u t := uniform (closedBall b R) hj
  have hs : ∀ᶠ u in 𝓝 y, ∀ t ∈ sphere b R, P u t :=
    ha.mono fun _ hu t ht => hu t (sphere_subset_closedBall ht)
  obtain ⟨Q⟩ := solver (CoreLimit.base ha.self_of_nhds) hz hd hR
  let v := fun w => pool (sphere b R) (coreTrace F w)
  let c := fun u => pool (sphere b R) (fun t => g (u,t))
  have hc : ∀ᶠ u in 𝓝 y, AnalyticAt ℂ c u := hs.mono fun _ hu => analytic _ (fun t ht => (hu _ ht).1)
  have ht := hc.self_of_nhds.continuousAt.tendsto
  have hq : ∀ᶠ u in 𝓝 y, AnalyticAt ℂ Q.v (c u) := ht.eventually Q.analytic.eventually_analyticAt
  refine ⟨⟨Q.v ∘ v,Q.v ∘ c,Q.r,Q.pos,Q.value,?_,?_,?_⟩⟩
  · filter_upwards [hs,hc,hq] with u hs hc hq
    have hv : Tendsto v (L.interiorFilter bg u) (𝓝 (c u)) := CoreLimit.uniform hs
    refine ⟨hq.comp hc,?_,hq.continuousAt.tendsto.comp hv⟩
    filter_upwards [hv.eventually hq.eventually_analyticAt,CoreLimit.trace hs] with w hq hw
    have ha : AnalyticAt ℂ v w := analytic (sphere b R) hw
    exact hq.comp ha
  · filter_upwards [hs,ha,ht.eventually (eventually_eventually_nhds.mpr Q.solves)] with u hs ha hu
    filter_upwards [(CoreLimit.uniform hs).eventually hu,CoreLimit.fiber ha] with w hw ha
    exact hw _ ha rfl
  filter_upwards [ha,ht.eventually Q.solves] with u ha hu
  exact hu _ (CoreLimit.base ha) rfl

variable (s : L.CoreSolution bg y b F g)

theorem CoreSolution.unique : ∀ᶠ x in (L.interiorFilter bg y) ×ˢ 𝓝 b,
    F (append x) = 0 ↔ s.value x.1 = x.2 := by
  filter_upwards [tendsto_fst.eventually s.solves.self_of_nhds,tendsto_snd.eventually (ball_mem_nhds b s.pos)] with x hv ht
  change coreTrace F x.1 x.2 = 0 ↔ _
  exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun h => h ▸ hv.zero⟩

theorem CoreSolution.eval {V : Point n (Y × ℂ) → ℂ} {v : Y × ℂ → ℂ}
    (h : L.CoreValue (liftBG bg ℂ) (y,b) V v) :
    L.CoreValue bg y (V ∘ insertArg s.value) (v ∘ graphArg s.center) := by
  have ha := s.admitted.at_base.1.continuousAt.tendsto
  rw [s.base] at ha
  filter_upwards [(tendsto_id.prodMk_nhds ha).eventually h,s.admitted] with u hh hu
  have ht := (L.interiorFilter_append bg u (s.center u)).comp (tendsto_id.prodMk hu.2.2)
  refine ⟨hh.1.comp_of_eq (analyticAt_id.prod hu.1) rfl,?_,hh.2.2.comp ht⟩
  filter_upwards [ht.eventually hh.2.1,hu.2.1] with w hw ha
  exact hw.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod ha)) rfl

end Hilbert16.Flags.Layout


