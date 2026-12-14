module

public import Hilbert16.Flags.StartLower
public import Hilbert16.Flags.OffsetScales

@[expose] public section

/-! The independent equation on a shrinking ordinary axis
has a regular limiting profile after division by the width. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} {A : B.Axis} {K : B.Scalar} {u a r : A.rest.Scalar}

private lemma intermediate {f : ℝ → ℝ} {x y : ℝ} (ha : AnalyticOnNhd ℝ f (uIcc x y)) :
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

theorem RootGraph.secant (h : A.RootGraph K u) (ha : ∀ᶠ w in B.ranges, AnalyticAt ℝ K w)
    {c : ℝ} (hc : Tendsto (Scales.jet K 1 A.dir) B.ranges (𝓝 c))
    {ι : Type} {l : Filter ι} {x : ι → A.rest.X × A.rest.Y} {v : ι → ℝ}
    (hx : Tendsto x l A.rest.ranges) (hv : Tendsto v l (𝓝 A.t)) :
    ∃ d : ι → ℝ,Tendsto d l (𝓝 c) ∧ ∀ᶠ w in l, A.field K (x w,v w) = d w * (v w - u (x w)) := by
  have hh : ∀ᶠ w in A.rest.ranges ×ˢ 𝓝 A.t, AnalyticAt ℝ (A.field K) w :=
    (A.put_limit.eventually ha).mono fun _ h => h.comp (A.analytic _)
  have hu := h.limit.comp hx
  have ht := analytic_segment hh hx hu hv
  let p := fun w t => t ∈ uIcc (u (x w)) (v w) ∧
    A.field K (x w,v w) - A.field K (x w,u (x w)) = deriv (fun z => A.field K (x w,z)) t * (v w - u (x w))
  let T := fun w => Classical.epsilon (p w)
  have he : ∀ᶠ w in l, p w (T w) := ht.mono fun w hw => Classical.epsilon_spec (intermediate hw)
  have hT := between_tendsto hu hv (he.mono fun _ hx => hx.1)
  have hd := hc.comp (A.put_limit.comp (hx.prodMk hT))
  refine ⟨_,hd,?_⟩
  filter_upwards [he,hx.eventually (h.zero.filter_mono A.rest.ranges_le_nearby)] with w he hz
  have hh := congrFun (A.jets (F := K) 1) (x w,T w)
  simp only [vertical,Elimination.jet,iteratedDeriv_one] at hh
  change A.field K (x w,u (x w)) = 0 at hz
  exact (sub_zero _).symm.trans (by rw [← hz,he.2,← hh]; rfl)

def scaled (A : B.Axis) (K : B.Scalar) (a r : A.rest.Scalar) (w : (A.rest.X × A.rest.Y) × ℝ) :=
  A.field K (w.1,a w.1 + r w.1 * w.2) / r w.1

theorem RootGraph.scaled_limit (h : A.RootGraph K u) (hK : ∀ᶠ w in B.ranges, AnalyticAt ℝ K w)
    {c s : ℝ} (hc : Tendsto (Scales.jet K 1 A.dir) B.ranges (𝓝 c))
    (ha : Tendsto a A.rest.ranges (𝓝 A.t)) (hr : Tendsto r A.rest.ranges (𝓝 0))
    (hn : ∀ᶠ w in A.rest.ranges, r w ≠ 0) (hs : Tendsto ((u-a)/r) A.rest.ranges (𝓝 s)) (t : ℝ) :
    Tendsto (A.scaled K a r) (A.rest.ranges ×ˢ 𝓝 t) (𝓝 (c*(t-s))) := by
  have hv : Tendsto (fun w => a w.1 + r w.1 * w.2) (A.rest.ranges ×ˢ 𝓝 t) (𝓝 A.t) := by
    simpa only [zero_mul,add_zero,comp_apply] using ((ha.comp tendsto_fst).add ((hr.comp tendsto_fst).mul tendsto_snd))
  obtain ⟨d,hd,he⟩ := h.secant hK hc tendsto_fst hv
  refine (hd.mul (tendsto_snd.sub (hs.comp tendsto_fst))).congr' ?_
  filter_upwards [he,tendsto_fst.eventually hn] with w he hn
  simp only [scaled,he,comp_apply,Pi.div_apply,Pi.sub_apply]
  field_simp
  ring

end Hilbert16.Elimination.Box.Axis


