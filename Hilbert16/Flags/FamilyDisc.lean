module

public import Hilbert16.Flags.FamilyGerm
public import Hilbert16.Flags.RootPerturb

@[expose] public section

/-! Uniform holomorphic traces of transfer families on fixed discs. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {J : Set (Y × X)} {D : Tree n (Y × X) (n+1)} {S : Set X} [CompactSpace S]

omit [NormedSpace ℝ Y] [NormedSpace ℝ X] in
lemma compact_ambient {P : Point n (Y × X) → Prop}
    (h : ∀ t ∈ S, ∀ᶠ u in L.ambient (fun i => bg i ∘ Prod.fst) (y,t), P u) :
    ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, P (append (w,t)) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have ha : ∀ᶠ z in (L.ambient bg y) ×ˢ 𝓝ˢ S, P (append z) :=
    hs.mem_prod_nhdsSet_of_forall fun t ht => (L.ambient_append bg y t).eventually (h t ht)
  exact eventually_prod_principal_iff.mp (ha.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))

def fiber (D : Tree n (Y × X) (n+1)) (w : Point n Y) (t : X) := D.root (append (w,t))
def baseFiber (D : Tree n (Y × X) (n+1)) (y : Y) (t : X) := D.centerValue (y,t)

variable (h : L.Family (fun i => bg i ∘ Prod.fst) J D)
  (hj : ∀ t ∈ S, J ∈ 𝓝 (y,t))
include h hj

omit [LocallyCompactSpace X] [CompactSpace S] in
lemma Family.analytic_baseFiber : AnalyticOnNhd ℂ (baseFiber D y) S :=
  fun t ht => (h.analytic_center _ (mem_of_mem_nhds (hj t ht))).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem Family.analytic_fiber : ∀ᶠ w in L.ambient bg y, AnalyticOnNhd ℂ (fiber D w) S := by
  filter_upwards [compact_ambient (fun t ht => h.ambient_analytic (hj t ht))] with w hw t ht
  have hu : AnalyticAt ℂ (fun s : X => (w.1,w.2,s)) t := analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (hw t ht).comp_of_eq hu rfl

theorem Family.fiber_limit : Tendsto (fun w => pool S (fiber D w)) (L.ambient bg y)
    (𝓝 (pool S (baseFiber D y))) := by
  have ha := h.analytic_baseFiber hj
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : ∀ᶠ w in L.ambient bg y, ∀ t ∈ S, ‖fiber D w t - baseFiber D y t‖ ≤ ε/2 := by
    apply compact_ambient (P := fun z => ‖D.root z - baseFiber D y z.2.2‖ ≤ ε/2)
    intro t ht
    have hd := h.ambient_limit (hj t ht)
    have hb := (ha _ ht).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (L.ambient_snd (fun i => bg i ∘ Prod.fst) (y,t)))
    have hh := (hd.sub hb).norm
    change Tendsto _ _ (𝓝 ‖D.centerValue (y,t) - D.centerValue (y,t)‖) at hh
    rw [sub_self,norm_zero] at hh
    exact hh.eventually_le_const (half_pos he)
  filter_upwards [h.analytic_fiber hj,ht] with w hw ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  have hg {g : X → ℂ} (hg : AnalyticOnNhd ℂ g S) : pool S g t = g t.val :=
    ODE.substitute_apply (fun u : S => (hg _ u.property).continuousAt) t
  rw [ContinuousMap.sub_apply,hg hw,hg ha]
  exact ht _ t.property

end Hilbert16.Flags.Layout


