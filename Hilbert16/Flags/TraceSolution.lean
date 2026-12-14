module

public import Hilbert16.Flags.TraceValue

@[expose] public section

/-! Transfer germs on a simple implicit graph and in a full neighborhood of it. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : E)


lemma interiorFilter_below [CompleteSpace Y] :
    Tendsto below (L.interiorFilter (liftBG bg E) (y,b)) (L.interiorFilter bg y) :=
  L.interiorFilter_map bg (x := (y,b)) analyticAt_fst

lemma interiorFilter_arg : Tendsto (fun x => x.2.2) (L.interiorFilter (liftBG bg E) (y,b)) (𝓝 b) :=
  continuous_snd.continuousAt.tendsto.comp (L.interiorFilter_snd (liftBG bg E) (y,b))

lemma interiorFilter_insert [LocallyCompactSpace E] {v : Point n Y → E}
    (hv : Tendsto v (L.interiorFilter bg y) (𝓝 b)) :
    Tendsto (insertArg v) (L.interiorFilter bg y) (L.interiorFilter (liftBG bg E) (y,b)) :=
  (L.interiorFilter_append bg y b).comp (tendsto_id.prodMk hv)

variable [NormedSpace ℝ Y] [NormedSpace ℝ E]
structure TraceSolution (F : Point n (Y × E) → E) (g : Y × E → E) where
  value : Point n Y → E
  center : Y → E
  limit : Tendsto value (L.interiorFilter bg y) (𝓝 b)
  base : center y = b
  analytic : AnalyticAt ℂ center y
  unique : ∀ᶠ x in L.interiorFilter (liftBG bg E) (y,b), F x = 0 ↔ value (below x) = x.2.2
  central : ∀ᶠ x in 𝓝 (y,b), g x = 0 ↔ center x.1 = x.2
  eval : ∀ {H h}, L.TraceValue (liftBG bg E) (y,b) H h →
    L.TraceValue bg y (H ∘ insertArg value) (h ∘ graphArg center)

variable {L bg y b} {F : Point n (Y × E) → E} {g : Y × E → E}

namespace TraceSolution
variable (s : L.TraceSolution bg y b F g)

lemma lift [LocallyCompactSpace E] :
    Tendsto (insertArg s.value) (L.interiorFilter bg y) (L.interiorFilter (liftBG bg E) (y,b)) :=
  L.interiorFilter_insert bg y b s.limit

lemma liftCenter : Tendsto (graphArg s.center) (𝓝 y) (𝓝 (y,b)) := by
  have ha := s.analytic.continuousAt.tendsto
  rw [s.base] at ha
  exact tendsto_id.prodMk_nhds ha

lemma solves [LocallyCompactSpace E] : ∀ᶠ x in L.interiorFilter bg y, F (insertArg s.value x) = 0 :=
  (s.lift.eventually s.unique).mono fun _ h => h.mpr rfl

lemma solves_center : ∀ᶠ x in 𝓝 y, g (graphArg s.center x) = 0 :=
  (s.liftCenter.eventually s.central).mono fun _ h => h.mpr rfl

lemma evalMap [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Point n (Y × E) → Z} {h : Y × E → Z}
    (hu : L.TraceMap (liftBG bg E) (y,b) H h) :
    L.TraceMap bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center) := fun p => s.eval (hu p)

lemma presented [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] : L.TraceMap bg y s.value s.center :=
  fun p => s.eval (TraceValue.ordinary ((p.analyticAt _).comp analyticAt_snd))

end TraceSolution

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {b : ℂ}

theorem TraceValue.solve (h : L.TraceValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun z => g (y,z)) b ≠ 0) :
    Nonempty (L.TraceSolution bg y b F g) := by
  obtain ⟨D,hD,hf,hg⟩ := h
  have he : baseFiber D y =ᶠ[𝓝 b] (fun z => g (y,z)) :=
    hg.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← he.deriv_eq] at hd
  obtain ⟨v⟩ := hD.core.solve (hg.self_of_nhds.trans hz) hd
  have hv := v.admitted.at_base.2.2
  rw [v.base] at hv
  refine ⟨⟨v.value,v.center,hv,v.base,v.admitted.at_base.1,?_,?_,?_⟩⟩
  · have hh := ((L.interiorFilter_below bg y b).prodMk (L.interiorFilter_arg bg y b)).eventually v.unique
    filter_upwards [hf,hh] with x hf hh
    rw [← hf]; exact hh
  · filter_upwards [hg,continuous_fst.continuousAt.tendsto.eventually v.central,
      continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds b v.pos)] with x hg hv ht
    rw [← hg]
    change baseFiber D x.1 x.2 = 0 ↔ v.center x.1 = x.2
    exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun he => by rw [← he]; exact hv.zero⟩
  intro H u hu
  obtain ⟨E,hE,hh,hc⟩ := hu
  obtain ⟨G,hG,hr,ht⟩ := v.evaluate hD hE
  have hb := v.admitted.at_base.1.continuousAt.tendsto
  rw [v.base] at hb
  exact ⟨G,hG,hr.trans (hh.comp_tendsto (L.interiorFilter_insert bg y b hv)),
    ht.trans (hc.comp_tendsto (tendsto_id.prodMk_nhds hb))⟩

end Hilbert16.Flags.Layout



