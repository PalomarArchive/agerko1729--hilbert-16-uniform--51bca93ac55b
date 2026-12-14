module

public import Hilbert16.Rotation.Arc
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# The two sides of the analytic displacement branch (§3.3, Step 2)

For the lower bound it suffices to produce one simple root from
each side of the branch, with a possibly different sign of the
parameter for each side. This avoids assigning an explicit order
of vanishing to the displacement.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation

noncomputable section

private theorem derivative_ne {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hz : ∀ᶠ r in 𝓝 (0:ℝ), g r = g 0 → r = 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → deriv g r ≠ 0 := by
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and (h.and hz))
    have h' {r : ℝ} (hr : r ∈ Ioo (-ε) ε) := he (show dist r 0 < ε by simpa [abs_lt] using hr)
    have hmid : ε/2 ∈ Ioo (-ε) ε := by constructor <;> linarith
    have hconst : g (ε/2) = g 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun _ hx => (h' hx).1.differentiableAt.differentiableWithinAt)
        (fun _ hx => (h' hx).2.1) hmid ⟨neg_neg_of_pos hε,hε⟩
    have := (h' hmid).2.2 hconst
    linarith
  exact eventually_nhdsWithin_iff.mp h

/-- The punctured graph of the parameter function consists of
simple zeros in the section coordinate. -/
theorem simple_branch {F : Plane → ℝ} (hf : AnalyticAt ℝ F 0) (h₀ : F 0 = 0)
    (hμ : deriv (fun μ => F (0,μ)) 0 ≠ 0)
    (hi : ∀ᶠ r in 𝓝 (0:ℝ), F (r,0) = 0 → r = 0) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → g r ≠ 0 ∧ F (r,g r) = 0 ∧ deriv (fun s => F (s,g r)) r ≠ 0 := by
  obtain ⟨g,he,hg,hev,_⟩ := analytic_event (a := 0) (t := 0) hf hμ
  change (∀ᶠ r in 𝓝 (0:ℝ), F (r,g r) = F 0) at hev
  rw [h₀] at hev
  have hz : ∀ᶠ r in 𝓝 (0:ℝ), g r = g 0 → r = 0 := by
    filter_upwards [hi,hev] with r hr hF heq
    rw [heq,he] at hF
    exact hr hF
  have hg' := derivative_ne hg hz
  have hd : fderiv ℝ F 0 (0,1) ≠ 0 := by
    have H := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' 0)) rfl
    exact H.deriv ▸ hμ
  have hdf : ∀ᶠ p in 𝓝 (0:Plane), fderiv ℝ F p (0,1) ≠ 0 :=
    (hf.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne hd
  have hl : Tendsto (fun r => (r,g r)) (𝓝 0) (𝓝 (0:Plane)) := by
    have h := (continuousAt_id.prodMk hg.continuousAt).tendsto
    simpa only [id_eq,he,show ((0,0):Plane) = 0 from rfl] using h
  refine ⟨g,he,hg,?_⟩
  filter_upwards [hz,hg',hg.eventually_analyticAt,hl.eventually hdf,
    hl.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr hev] with r hr hder ha hdf' hF hEq hne
  refine ⟨fun h => hne (hr (h.trans he.symm)),hEq.self_of_nhds,?_⟩
  let L := fderiv ℝ F (r,g r)
  have hchain := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk ha.differentiableAt.hasDerivAt)
  have hEq' : (fun s => F (s,g s)) =ᶠ[𝓝 r] (fun _ => 0) := hEq
  have hL : L (1,deriv g r) = 0 :=
    (hchain.congr_of_eventuallyEq hEq'.symm).unique (hasDerivAt_const _ _)
  have hx := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (g r)))
  intro hzero
  have hL' : L (1,0) = 0 := hx.deriv.symm.trans hzero
  have hh : ((1,deriv g r):Plane) = (1,0) + deriv g r • (0,1) := by simp
  rw [hh,map_add,map_smul,hL',zero_add,smul_eq_mul] at hL
  exact mul_ne_zero (hder hne) hdf' hL

def signed (b : Bool) (a : ℝ) : ℝ := if b then a else -a

private theorem root {g : ℝ → ℝ} {x : ℝ} (h₀ : g 0 = 0)
    (h : ContinuousOn g (uIcc 0 x)) (hne : g x ≠ 0) :
    ∃ b : Bool, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ r ∈ uIcc 0 x, r ≠ 0 ∧ g r = signed b a := by
  have hIv := intermediate_value_uIcc h
  rw [h₀] at hIv
  rcases lt_or_gt_of_ne hne with hn|hp
  · refine ⟨false,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hn)] with a ha
    have hm : -a ∈ uIcc 0 (g x) := by rw [uIcc_of_ge hn.le]; constructor <;> linarith [ha.1,ha.2]
    obtain ⟨r,hr,he⟩ := hIv hm
    exact ⟨r,hr,fun h => by rw [h,h₀] at he; linarith [ha.1],he⟩
  refine ⟨true,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hp] with a ha
  have hm : a ∈ uIcc 0 (g x) := by rw [uIcc_of_le hp.le]; exact Ioo_subset_Icc_self ha
  obtain ⟨r,hr,he⟩ := hIv hm
  exact ⟨r,hr,fun h => by rw [h,h₀] at he; linarith [ha.1],he⟩

theorem two_sides {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ) {C U : Set Plane}
    (hc : IsLimitCycle X C) (ho : IsOpen U) (hu : C ⊆ U) :
    ∃ sign : Bool → Bool, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ f : Bool → Set Plane, Injective f ∧
      ∀ b, IsHyperbolicOrbit (rotate X (signed (sign b) a)) (f b) ∧ f b ⊆ U := by
  obtain ⟨D⟩ := tour ha hc.1
  obtain ⟨g,he,hg,hs⟩ :=
    simple_branch D.analytic_disp D.disp_eq (D.transverse ha) (D.isolated ha hc)
  let p := fun r => (r,g r)
  have hl : Tendsto p (𝓝 0) (𝓝 (0:Plane)) := by
    have h := (continuousAt_id.prodMk hg.continuousAt).tendsto
    simpa only [id_eq,he,show ((0,0):Plane) = 0 from rfl] using h
  let f := fun r => D.orbit (p r)
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp (D.only_point ha)
  have hev : ∀ᶠ r in 𝓝 (0:ℝ), ContinuousAt g r ∧ point D.x D.v r ∈ f r ∧ p r ∈ A ∧ r ∈ B ∧
      (r ≠ 0 → g r ≠ 0 ∧ IsHyperbolicOrbit (rotate X (g r)) (f r) ∧ f r ⊆ U) := by
    filter_upwards [hg.eventually_analyticAt,hs,hl.eventually (D.hyperbolic ha),
      hl.eventually (D.inside ho hu),hl.eventually (D.runs ha),hl hA,hB] with r hr hs hh hi hr' hA' hB'
    refine ⟨hr.continuousAt,D.point_mem hr',hA',hB',?_⟩
    exact fun hn => ⟨(hs hn).1,hh (hs hn).2.1 (hs hn).2.2,hi⟩
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp hev
  let x := ε/2
  have hx : 0 < x := half_pos hε
  have hdata {r : ℝ} (hr : r ∈ Icc (-x) x) :=
    he' (show dist r 0 < ε by rw [Real.dist_eq,sub_zero,abs_lt]; dsimp [x] at hr; constructor <;> linarith [hr.1,hr.2])
  have hminus : uIcc 0 (-x) ⊆ Icc (-x) x := by
    rw [uIcc_of_ge (neg_nonpos.mpr hx.le)]
    exact Icc_subset_Icc le_rfl hx.le
  have hplus : uIcc 0 x ⊆ Icc (-x) x := by
    rw [uIcc_of_le hx.le]
    exact Icc_subset_Icc (neg_nonpos.mpr hx.le) le_rfl
  have H (y : ℝ) (hy : uIcc 0 y ⊆ Icc (-x) x) (hne : y ≠ 0) :=
    root he (fun r hr => (hdata (hy hr)).1.continuousWithinAt)
      ((hdata (hy right_mem_uIcc)).2.2.2.2 hne).1
  obtain ⟨s,hm⟩ := H (-x) hminus (neg_ne_zero.mpr hx.ne')
  obtain ⟨t,hp⟩ := H x hplus hx.ne'
  refine ⟨(fun b => if b then t else s),?_⟩
  filter_upwards [hm,hp] with a hm' hp'
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := hm'
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := hp'
  have du := hdata (hminus hu₁)
  have dv := hdata (hplus hv₁)
  have hd : f u ≠ f v := by
    intro eq
    have e : u = v := hab (a := (p v,u)) ⟨dv.2.2.1,du.2.2.2.1⟩ (eq.subset du.2.1)
    rw [uIcc_of_ge (neg_nonpos.mpr hx.le)] at hu₁
    rw [uIcc_of_le hx.le,← e] at hv₁
    exact hu₂ (le_antisymm hu₁.2 hv₁.1)
  refine ⟨(fun b => if b then f v else f u),?_,?_⟩
  · intro b c h
    cases b <;> cases c <;> simp_all
  intro b
  cases b
  · exact hu₃ ▸ (du.2.2.2.2 hu₂).2
  exact hv₃ ▸ (dv.2.2.2.2 hv₂).2

end
end Hilbert16.Rotation
