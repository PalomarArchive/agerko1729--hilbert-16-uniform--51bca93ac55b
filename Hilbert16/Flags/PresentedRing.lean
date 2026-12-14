module

public import Hilbert16.Flags.JetOperation
public import Hilbert16.Flags.Projected

@[expose] public section

/-! Signed expansions of all directional derivatives. A bounded
signed input can serve in any local analytic operation, including
inversion at a stable unit, after formally vanishing terms are removed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

def presented : B.GermRing where
  ring :=
    { carrier := G.Presented (incline B.Y) bg Prod.snd
      zero_mem' := G.presented_const _ _ _ 0
      one_mem' := G.presented_const _ _ _ 1
      neg_mem' := Presented.neg
      add_mem' := Presented.add
      mul_mem' := Presented.mul }
  germ := Presented.congr
  constants := G.presented_const _ _ _

variable {G bg} (h : G.Probe (incline B.Y) bg Prod.snd) {f : B.Scalar}
include h

lemma Probe.bounded_limit (hf : f ∈ (G.presented bg).ring) (hb : B.BoundedValues f) :
    ∃ c, Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨U,hu,he⟩ := h.bounded_trim hf hb
  exact ⟨_,Complex.continuous_re.continuousAt.tendsto.comp ((hu.core.at_base.2.2.comp h.interior).congr' he)⟩

lemma Probe.finite_value {c : ℝ} (hf : f ∈ (G.presented bg).ring) (ht : Tendsto f B.nearby (𝓝 c)) :
    ∃ U, D.M.LocalResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ U.centerValue (incline B.Y B.b) = c := by
  obtain ⟨U,hu,he⟩ := h.bounded_trim hf (Box.bounded_of_limit (ht.mono_left B.ranges_le_nearby))
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  exact ⟨U,hu,he,tendsto_nhds_unique ((hu.core.at_base.2.2.comp h.interior).congr' he)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)⟩

theorem Probe.operates : (G.presented bg).Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu he hc using fun i => h.finite_value (hf i) (tendsto_pi_nhds.mp ht i)
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  have hm : Tree.tipFeed U (incline B.Y B.b) = Complexify.lift b := by
    rw [Tree.center_feed]
    exact funext hc
  have hd := LocalResolved.operation hu (hm.symm ▸ hv)
  refine ⟨_,_,hd.choose_spec.1,hd.choose_spec.2.signed,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually he'] with w hw hh
  exact (congrArg V (funext hw)).trans hh

theorem Probe.stable_inverse (hf : f ∈ (G.presented bg).full) (hs : B.Stable f) :
    f⁻¹ ∈ (G.presented bg).full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := h.bounded_limit (mem hf) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact inverse h.operates hf ha (he ▸ hc)

lemma Probe.presented_ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) :
    g ∘ Prod.snd ∈ (G.presented bg).full := by
  have ht := h.limit.self_of_nhds
  intro k
  induction k generalizing g with
  | zero =>
    obtain ⟨V,hv,he⟩ := extend_local hg
    have ha := G.presented_atom (incline B.Y) bg Prod.snd 0 (f := g ∘ Prod.snd) hv (ht.eventually he)
    rw [Scales.one,one_mul] at ha
    exact ⟨ha,(ht.eventually hg.eventually_analyticAt).mono fun _ h => h.comp analyticAt_snd⟩
  | succ k ih =>
    refine ⟨ih hg,fun v => (ih (Scales.analytic_diff hg v.2)).congr ?_⟩
    filter_upwards [ht.eventually hg.eventually_analyticAt] with x hx
    have hd := (hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv
    exact (DFunLike.congr_fun hd v).symm

theorem Probe.presented_differentiated (hf : f ∈ (G.presented bg).full) : G.W.Differentiated f := by
  refine ⟨(Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby,fun g hg k v => ?_⟩
  have hu := (G.presented bg).full.sub_mem (jet hf k v) (h.presented_ordinary (axial_analytic hg k v))
  rcases h.presented_order (mem hu) with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact .inr he

theorem Probe.presented_full_pull {A : B.Axis} {H : StateGraph D A.rest}
    {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ} {u : A.rest.Scalar} {K : B.Scalar}
    (hK : K ∈ (G.presented bg).full) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1)
    (hf : f ∈ (G.presented bg).full) : f ∘ A.plan u ∈ (H.presented bh).full :=
  pull (S := H.presented bh) h.operates hK hc (fun _ hk =>
    h.presented_pull (mem hK) (h.presented_differentiated hK) hc hw hv hp (mem hk)) hf

end Hilbert16.Insertion.StateGraph


