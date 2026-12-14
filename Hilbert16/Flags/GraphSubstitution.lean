module

public import Hilbert16.Flags.GraphCenter

@[expose] public section

/-! Solving for the restricted coordinate in its own convergent monomials. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Scales Flags
variable {B : Box} {A : B.Axis} {K : B.Scalar} {u : A.rest.Scalar} {n : ℕ}
  {W : Scales B n} {V : Scales A.rest n} (h : A.RootGraph K u)

def Aligned (W : Scales B n) (V : Scales A.rest n) (u : A.rest.Scalar) :=
  ∀ i, W.Z i ∘ A.plan u =ᶠ[A.rest.nearby] V.Z i

lemma Aligned.monomial (ha : Aligned W V u) (e : Exponent n) :
    W.monomial e ∘ A.plan u =ᶠ[A.rest.nearby] V.monomial e := by
  filter_upwards [eventually_all.mpr ha] with x hx
  simp only [comp_apply,Scales.monomial,charge,Finset.sum_apply,Pi.smul_apply]
  exact congrArg (fun s : ℝ => Real.exp (-s)) (Finset.sum_congr rfl (fun i _ => congrArg (ofLex e i • ·) (hx i)))

include h

lemma RootGraph.analytic_scales (ha : Aligned W V u) (hw : W.Analytic) : V.Analytic := by
  filter_upwards [h.plan_analytic,h.plan_goes.eventually hw,eventually_all.mpr (fun i => eventually_bind.mp (ha i))]
    with x hu hw he i
  exact ((hw i).comp hu).congr (he i)

lemma RootGraph.profile {g : B.Y → ℝ} (hg : B.Limits K g) :
    A.profile g A.t = 0 ∧ deriv (A.profile g) A.t ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h.simple
  have : B.ranges.NeBot := B.hits.neBot
  have : A.rest.ranges.NeBot := A.rest.hits.neBot
  have hv := h.base.comp A.put_limit
  have hh := ht.comp A.put_limit
  rw [A.jets 1] at hh
  have h₀ := A.vertical_limit hg 0
  rw [vertical_zero] at h₀
  have h₁ := A.vertical_limit hg 1
  have he := tendsto_nhds_unique h₀ hv
  have hj := tendsto_nhds_unique h₁ hh
  simp only [Elimination.jet,iteratedDeriv_zero] at he
  simp only [Elimination.jet,iteratedDeriv_one] at hj
  exact ⟨he,hj.symm ▸ hc⟩

theorem RootGraph.read (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) :
    V.AnalyticRead u := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := hk.read hw.analytic (Box.bounded_of_limit h.base)
  let g := fun y => F (y,0)
  have hg : AnalyticAt ℝ g B.b := hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hf' : ∀ᶠ y in 𝓝 B.b, AnalyticAt ℝ F (y,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf.eventually_analyticAt
  have ht : B.Converges K g := by
    filter_upwards [hf',Box.ordinary_near (he.filter_mono B.ranges_le_nearby)] with y hf he
    have hu : Tendsto (W.args s) (B.free ×ˢ 𝓝 y) (𝓝 (y,0)) :=
      tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun j => W.small (hs j) y)
    exact (hf.continuousAt.tendsto.comp hu).congr' he
  obtain ⟨hz,hd⟩ := h.profile ((hk.differentiated hw).limits hg ht)
  let E := Generated.Space A.E I ℝ
  let p : E := (A.b,0)
  let U := fun w : E × ℝ => F (A.read (w.1.1,w.2),w.1.2)
  have hu : AnalyticAt ℝ U (p,A.t) := by
    have hh : AnalyticAt ℝ (fun w : E × ℝ => A.read (w.1.1,w.2)) (p,A.t) :=
      analyticAt_const.add ((A.e.analyticAt _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))
    exact hf.comp_of_eq (hh.prod (analyticAt_snd.comp analyticAt_fst)) (Prod.ext (A.read_coords _) rfl)
  have hi : (fderiv ℝ (fun z => U (p,z)) A.t).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),by
      ext; change (1:ℝ)*deriv (A.profile g) A.t = _; rw [one_mul]; rfl⟩
  have hv := h.analytic_scales ha hw.analytic
  have hr : V.AnalyticRead (V.args s) := V.read_args hs analyticAt_id
  have hp := ((V.args_limit hv hs).mono_left A.rest.ranges_le_nearby).comp A.rest.hits
  obtain ⟨v,hv,_,_,heq⟩ := hr.solve hv hp hu hz hi
  refine hv.congr ?_
  filter_upwards [(tendsto_id.prodMk h.near_limit).eventually heq,h.nearby.eventually he,h.zero,
    eventually_all.mpr (fun i => ha.monomial (s i))] with q heq he hz hm
  apply heq.mp
  have hh : W.args s (A.plan u q) = (A.read (q.2,u q),fun i => V.monomial (s i) q) :=
    Prod.ext rfl (funext hm)
  change F (W.args s (A.plan u q)) = _ at he
  rw [hh] at he
  exact he.trans hz

theorem RootGraph.pull (ha : Aligned W V u) (hw : W.Differential) (hk : W.Regular K) :
    W.Pull V (A.plan u) := by
  have ho := (V.read_ordinary analyticAt_id).prod (h.read ha hw hk)
  refine ⟨h.nearby,ho.map (p := A.read) (fun _ => analyticAt_const.add (A.e.analyticAt _)),fun i => ?_⟩
  obtain ⟨a,hf⟩ := V.forms_le_corrected (V.scale_mem i)
  exact ⟨a,hf.congr ((ha i).symm.add (EventuallyEq.rfl))⟩

end Hilbert16.Elimination.Box.Axis

