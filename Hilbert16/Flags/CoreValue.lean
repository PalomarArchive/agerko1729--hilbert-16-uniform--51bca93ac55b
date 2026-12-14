module

public import Hilbert16.Flags.InteriorFilter

@[expose] public section

/-! Holomorphic germs with locally uniform limits on the staged complex cores. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type*} {Y X : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def CoreLimit (F : Point n Y → ℂ) (g : Y → ℂ) :=
  AnalyticAt ℂ g y ∧ (∀ᶠ w in L.interiorFilter bg y, AnalyticAt ℂ F w) ∧
    Tendsto F (L.interiorFilter bg y) (𝓝 (g y))

def CoreValue (F : Point n Y → ℂ) (g : Y → ℂ) := ∀ᶠ u in 𝓝 y, L.CoreLimit bg u F g

variable {L bg y} {D : Tree n Y (n+1)} {J : Set Y} {e : Exponent (n+1)}

theorem Certified.coreValue (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y)
    (ha : ∀ᶠ A in atTop, L.OuterAll A bg J D.root) :
    L.CoreValue bg y (D.root / powerFn e) (D.array e.toList) := by
  filter_upwards [eventually_eventually_nhds.mpr hj] with u hu
  have hh : ∀ᶠ x in L.ambient bg u, AnalyticAt ℂ D.root x := ⟨J,hu,ha⟩
  exact ⟨h.legal.analytic_array _ _ (mem_of_mem_nhds hu),
    (hh.filter_mono (L.interiorFilter_le _ _)).mono fun _ hx => hx.div (analytic_powerFn _ e) (Complex.exp_ne_zero _),
    h.interior_limit hv hu⟩

variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

theorem CoreValue.map [CompleteSpace Y] {F : Point n Y → ℂ} {g : Y → ℂ}
    {k : X → Y} (h : L.CoreValue bg (k x) F g) (hk : AnalyticAt ℂ k x) :
    L.CoreValue (fun i => bg i ∘ k) x (F ∘ Prod.map id k) (g ∘ k) := by
  filter_upwards [hk.eventually_analyticAt,hk.continuousAt.tendsto.eventually h] with u hk hu
  have ht := L.interiorFilter_map bg hk
  refine ⟨hu.1.comp hk,?_,hu.2.2.comp ht⟩
  filter_upwards [ht.eventually hu.2.1,(L.interiorFilter_snd _ u).eventually hk.eventually_analyticAt] with w hw hh
  exact hw.comp_of_eq (analyticAt_fst.prod (hh.comp_of_eq analyticAt_snd rfl)) rfl

variable [LocallyCompactSpace X] {S : Set X} [CompactSpace S]

lemma compact_interior {P : Point n (Y × X) → Prop}
    (h : ∀ t ∈ S, ∀ᶠ u in L.interiorFilter (liftBG bg X) (y,t), P u) :
    ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, P (append (w,t)) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have ha : ∀ᶠ z in (L.interiorFilter bg y) ×ˢ 𝓝ˢ S, P (append z) :=
    hs.mem_prod_nhdsSet_of_forall fun t ht => (L.interiorFilter_append bg y t).eventually (h t ht)
  exact eventually_prod_principal_iff.mp (ha.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))

def coreTrace (F : Point n (Y × X) → ℂ) (w : Point n Y) (t : X) := F (append (w,t))

variable {F : Point n (Y × X) → ℂ} {g : Y × X → ℂ}
  (h : ∀ t ∈ S, L.CoreLimit (liftBG bg X) (y,t) F g)
include h

omit [LocallyCompactSpace X] [CompactSpace S] in
lemma CoreLimit.base : AnalyticOnNhd ℂ (fun t => g (y,t)) S :=
  fun _ ht => (h _ ht).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma CoreLimit.trace : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, AnalyticAt ℂ (F ∘ append) (w,t) := by
  filter_upwards [compact_interior (fun t ht => (h t ht).2.1)] with w hw t ht
  have ha : AnalyticAt ℂ (append : Point n Y × X → Point n (Y × X)) (w,t) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact (hw _ ht).comp_of_eq ha rfl

lemma CoreLimit.fiber : ∀ᶠ w in L.interiorFilter bg y, AnalyticOnNhd ℂ (coreTrace F w) S :=
  (CoreLimit.trace h).mono fun _ hw _ ht => (hw _ ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem CoreLimit.uniform : Tendsto (fun w => pool S (coreTrace F w)) (L.interiorFilter bg y)
    (𝓝 (pool S (fun t => g (y,t)))) := by
  have ha := CoreLimit.base h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, ‖coreTrace F w t - g (y,t)‖ ≤ ε/2 := by
    apply compact_interior (P := fun z => ‖F z - g (y,z.2.2)‖ ≤ ε/2)
    intro t ht
    have hb := (ha _ ht).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (L.interiorFilter_snd (liftBG bg X) (y,t)))
    have hh := ((h t ht).2.2.sub hb).norm
    change Tendsto _ _ (𝓝 ‖g (y,t) - g (y,t)‖) at hh
    rw [sub_self,norm_zero] at hh
    exact hh.eventually_le_const (half_pos he)
  filter_upwards [CoreLimit.fiber h,ht] with w hw ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  have hg {g : X → ℂ} (hg : AnalyticOnNhd ℂ g S) : pool S g t = g t.val :=
    ODE.substitute_apply (fun u : S => (hg _ u.property).continuousAt) t
  rw [ContinuousMap.sub_apply,hg hw,hg ha]
  exact ht _ t.property

end Hilbert16.Flags.Layout

