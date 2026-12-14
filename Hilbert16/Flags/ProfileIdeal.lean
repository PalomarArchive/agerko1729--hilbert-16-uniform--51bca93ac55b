module

public import Hilbert16.Flags.MoveOrder
public import Hilbert16.Flags.CoordinateDivision

@[expose] public section

/-! Analytic functions vanishing on the limiting graph belong
locally to the principal ideal of the regular equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} {A : B.Axis} {u : A.rest.Scalar} {v : A.E → ℝ} {F K : B.Scalar} {f g : B.Y → ℝ}

def graphSection (A : B.Axis) (v : A.E → ℝ) (z : A.E) := A.read (z,v z)

structure OrdinarySection (A : B.Axis) (v : A.E → ℝ) : Prop where
  analytic : AnalyticAt ℝ v A.b
  center : v A.b = A.t

namespace OrdinarySection
variable (h : A.OrdinarySection v)
include h

lemma origin : A.graphSection v A.b = B.b := by
  rw [graphSection,h.center]; exact A.read_coords _

lemma regular : AnalyticAt ℝ (A.graphSection v) A.b :=
  analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_id.prod h.analytic))

lemma goes : Tendsto (A.graphSection v) (𝓝 A.b) (𝓝 B.b) :=
  h.origin ▸ h.regular.continuousAt.tendsto

lemma converges (hu : A.rest.Converges u v) (hf : B.Converges F f) :
    A.rest.Converges (F ∘ A.plan u) (f ∘ A.graphSection v) := by
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  filter_upwards [h.goes.eventually hf,hu] with y hf hu
  exact hf.comp (tendsto_fst.prodMk ((hc.tendsto _).comp (tendsto_snd.prodMk_nhds hu)))

lemma vanishes (hu : A.rest.Converges u v) (hf : B.Converges K g) (he : K ∘ A.plan u =ᶠ[A.rest.nearby] 0) :
    g ∘ A.graphSection v =ᶠ[𝓝 A.b] 0 := by
  have : A.rest.free.NeBot := A.rest.hx.neBot
  filter_upwards [h.converges hu hf,Box.ordinary_near (he.filter_mono A.rest.ranges_le_nearby)] with y hh he
  change K ∘ A.plan u =ᶠ[A.rest.free ×ˢ 𝓝 y] 0 at he
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' he.symm)

lemma factor (hf : AnalyticAt ℝ f B.b) (he : f ∘ A.graphSection v =ᶠ[𝓝 A.b] 0) :
    ∃ r : B.Y → ℝ,AnalyticAt ℝ r B.b ∧ r B.b = deriv (A.profile f) A.t ∧
      ∀ᶠ y in 𝓝 B.b,f y = ((A.coords y).2 - v (A.coords y).1)*r y := by
  let U := fun x : A.E × ℝ => A.read (x.1,x.2+v x.1)
  let V := fun y : B.Y => ((A.coords y).1,(A.coords y).2 - v (A.coords y).1)
  let p := (A.b,(0:ℝ))
  have hU : AnalyticAt ℝ U p := analyticAt_const.add ((A.e.analyticAt _).comp
    (analyticAt_fst.prod (analyticAt_snd.add (h.analytic.comp_of_eq analyticAt_fst rfl))))
  have hV : AnalyticAt ℝ V B.b := by
    have hc : AnalyticAt ℝ A.coords B.b := (A.e.symm.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    exact (analyticAt_fst.comp hc).prod ((analyticAt_snd.comp hc).sub (h.analytic.comp_of_eq (analyticAt_fst.comp hc) rfl))
  have hUp : U p = B.b := by change A.read (_,0+_) = _;rw [zero_add];exact h.origin
  have hVp : V B.b = p := by change (A.b,A.t - v A.b) = _;rw [h.center,sub_self]
  obtain ⟨C,R,_,hR,hr⟩ := Weierstrass.coordinate_division (hf.comp_of_eq hU hUp) 1
  simp only [Fin.sum_univ_one,Fin.val_zero,pow_zero,one_mul,pow_one,comp_apply] at hr
  have hz : C 0 =ᶠ[𝓝 A.b] 0 := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hr,he] with y hy he
    simpa [U,graphSection] using hy.symm.trans (show f (U (y,0)) = 0 by simpa [U,graphSection] using he)
  have ht : ∀ᶠ z in 𝓝 p,f (U z) = z.2 * R z := by
    filter_upwards [hr,(continuous_fst.tendsto p).eventually hz] with z hr hz
    rwa [hz,Pi.zero_apply,zero_add] at hr
  refine ⟨R ∘ V,hR.comp_of_eq hV hVp,?_,?_⟩
  · let w := fun x : ℝ => (A.b,x-A.t)
    have hw : AnalyticAt ℝ w A.t := analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
    have hwp : w A.t = p := by simp [w,p]
    have he : A.profile f =ᶠ[𝓝 A.t] (fun x => (x-A.t)*R (w x)) := by
      filter_upwards [(hwp ▸ hw.continuousAt.tendsto).eventually ht] with x ht
      simpa only [U,w,h.center,sub_add_cancel,profile] using ht
    have hd := ((hasDerivAt_id A.t).sub_const A.t).mul (hR.comp_of_eq hw hwp).differentiableAt.hasDerivAt
    rw [he.deriv_eq]
    change (R ∘ V) B.b = deriv ((fun x => x-A.t) * (R ∘ w)) A.t
    simpa only [comp_apply,id_eq,hVp,hwp,sub_self,one_mul,zero_mul,add_zero] using hd.deriv.symm
  filter_upwards [(hVp ▸ hV.continuousAt.tendsto).eventually ht] with y ht
  simpa only [U,V,sub_add_cancel,Prod.mk.eta,read_coords,comp_apply] using ht

theorem ideal (hf : AnalyticAt ℝ f B.b) (he : f ∘ A.graphSection v =ᶠ[𝓝 A.b] 0)
    (hg : AnalyticAt ℝ g B.b) (hk : g ∘ A.graphSection v =ᶠ[𝓝 A.b] 0)
    (hd : deriv (A.profile g) A.t ≠ 0) :
    ∃ s : B.Y → ℝ,AnalyticAt ℝ s B.b ∧ f =ᶠ[𝓝 B.b] s*g := by
  obtain ⟨r,hr,_,he⟩ := h.factor hf he
  obtain ⟨q,hq,hp,hk⟩ := h.factor hg hk
  have hn : q B.b ≠ 0 := hp.symm ▸ hd
  refine ⟨r/q,hr.div hq hn,?_⟩
  filter_upwards [he,hk,hq.continuousAt.tendsto.eventually_ne hn] with y he hk hn
  simp only [Pi.mul_apply,Pi.div_apply,he,hk]
  field_simp

end OrdinarySection
end Hilbert16.Elimination.Box.Axis


