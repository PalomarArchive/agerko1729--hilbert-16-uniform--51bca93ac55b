module

public import Hilbert16.Flags.ChainBound

@[expose] public section

/-! Pointwise normalization of the regular displacement on all
ordinary targets near the center, without a scale-loss condition. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Flags
variable {B : Box} {A : B.Axis} {K : B.Scalar} {u : A.rest.Scalar} {v : A.E → ℝ} {g : B.Y → ℝ}

private lemma betweenPoint {f : ℝ → ℝ} {x y : ℝ} (ha : AnalyticOnNhd ℝ f (uIcc x y)) :
    ∃ t ∈ uIcc x y,f y - f x = deriv f t * (y-x) := by
  have hi (u v : ℝ) (h : u < v) (hh : AnalyticOnNhd ℝ f (uIcc u v)) :
      ∃ t ∈ uIcc u v,f v - f u = deriv f t * (v-u) := by
    rw [uIcc_of_le h.le] at hh ⊢
    obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope f h hh.continuousOn (hh.differentiableOn.mono Ioo_subset_Icc_self)
    exact ⟨t,Ioo_subset_Icc_self ht,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp hs |>.symm⟩
  rcases lt_trichotomy x y with h|h|h
  · exact hi _ _ h ha
  · subst y; exact ⟨x,left_mem_uIcc,by simp⟩
  rw [uIcc_comm] at ha ⊢
  obtain ⟨t,ht,he⟩ := hi _ _ h ha
  exact ⟨t,ht,by linarith⟩

variable (hu : A.RootGraph K u) (ha : ∀ᶠ w in B.ranges,AnalyticAt ℝ K w) (hv : AnalyticAt ℝ v A.b)
  (h₀ : v A.b = A.t)
include hu ha hv h₀

lemma RootGraph.converges_frozen (hs : A.rest.Small (K ∘ A.plan (v ∘ Prod.snd))) :
    A.rest.Converges u v := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have ht : Tendsto a A.rest.ranges (𝓝 A.t) := by
    rw [← h₀];exact hv.continuousAt.tendsto.comp tendsto_snd
  obtain ⟨c,hc,hc'⟩ := hu.simple
  obtain ⟨d,hd,he⟩ := hu.secant ha hc' tendsto_id ht
  have hb := ((hd.inv₀ hc).norm.eventually_le_const (lt_add_one _))
  have hn := hd.eventually_ne hc
  filter_upwards [hs,hv.eventually_analyticAt,Box.ordinary_near he,Box.ordinary_near hb,Box.ordinary_near hn]
    with y hs hy he hb hn
  have ht : Tendsto a (A.rest.free ×ˢ 𝓝 y) (𝓝 (v y)) := hy.continuousAt.tendsto.comp tendsto_snd
  have hh := ht.sub (hs.zero_mul_isBoundedUnder_le ⟨_,hb⟩)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [he,hn] with w he hn
  change a w - A.field K (w,a w) * (d w)⁻¹ = u w
  change A.field K (w,a w) = d w * (a w - u w) at he
  rw [he]; field_simp; ring

theorem RootGraph.frozen_secant (hs : A.rest.Small (K ∘ A.plan (v ∘ Prod.snd)))
    (hg : B.Converges (Scales.jet K 1 A.dir) g) :
    ∃ d : A.rest.Scalar,A.rest.Converges d (fun y => g (A.read (y,v y))) ∧
      K ∘ A.plan (v ∘ Prod.snd) =ᶠ[A.rest.ranges] d * (v ∘ Prod.snd - u) := by
  let a : A.rest.Scalar := v ∘ Prod.snd
  have ht : Tendsto a A.rest.ranges (𝓝 A.t) := by
    rw [← h₀];exact hv.continuousAt.tendsto.comp tendsto_snd
  have hh : ∀ᶠ w in A.rest.ranges ×ˢ 𝓝 A.t,AnalyticAt ℝ (A.field K) w :=
    (A.put_limit.eventually ha).mono fun _ h => h.comp (A.analytic _)
  let p := fun w t => t ∈ uIcc (u w) (a w) ∧
    A.field K (w,a w) - A.field K (w,u w) = deriv (fun z => A.field K (w,z)) t * (a w - u w)
  let T := fun w => Classical.epsilon (p w)
  have he : ∀ᶠ w in A.rest.ranges,p w (T w) :=
    (analytic_segment hh tendsto_id hu.limit ht).mono fun w hw => Classical.epsilon_spec (betweenPoint hw)
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have hT : Tendsto (fun y => A.read (y,v y)) (𝓝 A.b) (𝓝 B.b) := by
    rw [← A.read_coords B.b,show A.coords B.b = (A.b,A.t) from rfl,← h₀]
    exact (hc.tendsto _).comp (tendsto_id.prodMk_nhds hv.continuousAt.tendsto)
  refine ⟨Scales.jet K 1 A.dir ∘ A.plan T,?_,?_⟩
  · filter_upwards [hu.converges_frozen ha hv h₀ hs,hv.eventually_analyticAt,Box.ordinary_near he,hT.eventually hg]
      with y hu hv he hg
    have ht : Tendsto T (A.rest.free ×ˢ 𝓝 y) (𝓝 (v y)) :=
      between_tendsto hu (hv.continuousAt.tendsto.comp tendsto_snd) (he.mono fun _ h => h.1)
    exact hg.comp (tendsto_fst.prodMk ((hc.tendsto _).comp (tendsto_snd.prodMk_nhds ht)))
  filter_upwards [he,hu.zero.filter_mono A.rest.ranges_le_nearby] with w he hz
  have hh := congrFun (A.jets (F := K) 1) (w,T w)
  simp only [vertical,Elimination.jet,iteratedDeriv_one] at hh
  change A.field K (w,u w) = 0 at hz
  change A.field K (w,a w) = _
  exact (sub_zero _).symm.trans (by rw [← hz,he.2,← hh];rfl)

theorem RootGraph.displacement_first (hg : B.Converges (Scales.jet K 1 A.dir) g) (hg' : AnalyticAt ℝ g B.b)
    {n : ℕ} {W : Scales A.rest n} (P : W.First (K ∘ A.plan (v ∘ Prod.snd))) (hp : 0 < P.order) :
    ∃ Q : W.First (u - v ∘ Prod.snd),Q.order = P.order := by
  obtain ⟨d,hd,he⟩ := hu.frozen_secant ha hv h₀ (P.small hp) hg
  let H := fun y => g (A.read (y,v y))
  have hh : A.read (A.b,v A.b) = B.b := by rw [h₀];exact A.read_coords _
  have hH : AnalyticAt ℝ H A.b := hg'.comp_of_eq
    (analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_id.prod hv))) hh
  have hN : H A.b ≠ 0 := by
    obtain ⟨c,hc,hc'⟩ := hu.simple
    have : B.free.NeBot := B.hx.neBot
    unfold H
    rw [hh,tendsto_nhds_unique hg.self_of_nhds hc']
    exact hc
  have hn := hH.continuousAt.tendsto.eventually_ne hN
  refine ⟨⟨P.order,-P.coeff/H,P.analytic.neg.div hH hN,?_,?_⟩,rfl⟩
  · intro hz
    apply P.nonzero
    filter_upwards [hz,hn] with y hy hn
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hn)
  filter_upwards [P.limit,hd,hn,Box.ordinary_near he] with y hp hd hn he
  refine (hp.neg.div hd hn).congr' ?_
  filter_upwards [he,hd.eventually_ne hn] with w he hn
  simp only [Scales.normalize,Pi.div_apply,Pi.mul_apply,Pi.sub_apply,he]
  field_simp
  ring

end Hilbert16.Elimination.Box.Axis


