module

public import Hilbert16.Flags.Intrinsic.Seam

@[expose] public section

/-! Analytic representatives determined on the chart germs agree
also at all free inputs with a small independent displacement. -/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination.Box
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Box} {f g : B.X × B.Y → Y}

theorem unique_blur (hf : ∀ᶠ q in B.blurred,AnalyticAt ℝ f q) (hg : ∀ᶠ q in B.blurred,AnalyticAt ℝ g q)
    (he : f =ᶠ[B.nearby] g) : f =ᶠ[B.blurred] g := by
  obtain ⟨S,hS,J,hJ,h⟩ := mem_prod_iff.mp (hf.and hg)
  obtain ⟨X,hX,W,hW,hw⟩ := mem_prod_iff.mp hS
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨A,hA,U,hU,hu⟩ := mem_prod_iff.mp (eventually_bind.mp he)
  have ht : ∀ᶠ t in B.blur,∃ x ∈ X ∩ A,∃ z ∈ ball 0 r,t = x+z := by
    change ∀ᶠ p in B.free ×ˢ 𝓝 (0:B.X),∃ x ∈ X ∩ A,∃ z ∈ ball 0 r,p.1+p.2 = x+z
    filter_upwards [tendsto_fst.eventually (inter_mem hX hA),tendsto_snd.eventually (ball_mem_nhds _ hr)] with p hx hz
    exact ⟨_,hx,_,hz,rfl⟩
  filter_upwards [tendsto_fst.eventually ht,tendsto_snd.eventually (inter_mem hJ hU)] with p ht hy
  obtain ⟨x,⟨hx,ha⟩,z,hz,hp⟩ := ht
  let e := fun w : B.X => (x+w,p.2)
  have ha' (w) : AnalyticAt ℝ e w := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have hg' (w) (hv : w ∈ ball 0 r) : AnalyticAt ℝ f (e w) ∧ AnalyticAt ℝ g (e w) :=
    h ⟨hw (a:=(x,w)) ⟨hx,hb hv⟩,hy.1⟩
  have ha₁ : AnalyticOnNhd ℝ (f ∘ e) (ball 0 r) := fun w hv => (hg' w hv).1.comp (ha' _)
  have ha₂ : AnalyticOnNhd ℝ (g ∘ e) (ball 0 r) := fun w hv => (hg' w hv).2.comp (ha' _)
  have h₀ : f =ᶠ[𝓝 (e 0)] g := by
    rw [show e 0 = (x,p.2) from Prod.ext (add_zero _) rfl]
    exact hu ⟨ha,hy.2⟩
  have hq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ (convex_ball _ _).isPreconnected
    (mem_ball_self hr) (h₀.comp_tendsto (ha' _).continuousAt.tendsto) hz
  simpa only [comp_apply,show e z = p from Prod.ext hp.symm rfl] using hq

lemma blur_slope {u v : B.Scalar} {t : B.X × B.Y} (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ u q)
    (hb : ∀ᶠ q in B.blurred,AnalyticAt ℝ v q) {k : B.Scalar} (hf : u =ᶠ[B.nearby] k)
    (hg : v =ᶠ[B.nearby] Scales.diff k t) : Scales.diff u t =ᶠ[B.blurred] v := by
  apply unique_blur (ha.mono fun _ h => Scales.analytic_diff h _) hb
  apply Filter.EventuallyEq.trans _ hg.symm
  refine eventually_bind.mpr ?_
  filter_upwards [eventually_bind.mp hf] with x hx
  exact (Filter.EventuallyEq.fderiv (𝕜:=ℝ) hx).mono fun _ h => DFunLike.congr_fun h t

end Hilbert16.Elimination.Box

namespace Hilbert16.Insertion.StateGraph
open Elimination
variable {B : Box} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : B.X × B.Y → Y}

lemma TraceOnBlur.at_center (T : TraceOnBlur (B:=B) f) {c : Y} (ht : Tendsto f B.ranges (𝓝 c)) :
    Tendsto T.value B.blurred (𝓝 c) := by
  obtain ⟨b,hb⟩ := T.limit.self_of_nhds
  have : B.ranges.NeBot := B.hits.neBot
  have he := tendsto_nhds_unique ((hb.mono_left B.ranges_le_blurred).congr' (T.reads.filter_mono B.ranges_le_nearby)) ht
  exact he ▸ hb

theorem Reports.limit_blur {α : Type} {D : System α} {G : StateGraph D B} {R : B.GermRing}
    (h : G.Reports R) {f k : B.Scalar} (hf : f ∈ R.full) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c))
    (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ k q) (he : k =ᶠ[B.nearby] f) : Tendsto k B.blurred (𝓝 c) := by
  obtain ⟨T⟩ := h.trace hf ht
  exact (T.at_center ht).congr' (Box.unique_blur T.analytic ha (T.reads.trans he.symm))

end Hilbert16.Insertion.StateGraph
