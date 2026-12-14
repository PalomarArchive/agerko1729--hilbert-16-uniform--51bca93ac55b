module

public import Hilbert16.Insertion.JetCore
public import Hilbert16.Insertion.BoundedSlope

@[expose] public section

/-! Closure of analytic cores, tested against every slower rate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Core
open Flags Implicit

variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {l : Filter X} {f : X → E} {g : X → F}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem bound_of_all (h : ∀ p ≤ l, ∀ U, Tendsto U p atTop → Rate p U 0 f) :
    ∃ C : ℝ, ∀ᶠ z in l, ‖f z‖ ≤ C := by
  let N := fun z => ‖f z‖
  let p := l ⊓ comap N atTop
  have hv : Tendsto N p atTop := tendsto_comap.mono_left inf_le_right
  have he := h p inf_le_left (Real.log ∘ N) (Real.tendsto_log_atTop.comp hv) (-1/2) (by norm_num)
  have hn : ∅ ∈ p := by
    filter_upwards [he,hv.eventually_gt_atTop 1] with z hz ht
    have hd : Real.exp (-(-1/2)*Real.log (N z)) < N z := by
      calc
        _ < Real.exp (Real.log (N z)) := Real.exp_lt_exp.mpr (by linarith [Real.log_pos ht])
        _ = _ := Real.exp_log (lt_trans zero_lt_one ht)
    exact (hd.not_ge hz).elim
  obtain ⟨s,hs,t,ht,he⟩ := mem_inf_iff_superset.mp hn
  obtain ⟨A,hA,ha⟩ := mem_comap.mp ht
  obtain ⟨C,hC⟩ := eventually_atTop.mp hA
  exact ⟨C,(show ∀ᶠ z in l, z ∈ s from hs).mono fun z hz => le_of_not_gt fun hgt => he (a := z) ⟨hz,ha (hC _ hgt.le)⟩⟩

theorem of_rates (ha : ∀ᶠ z in l, AnalyticAt ℝ f z)
    (h : ∀ p ≤ l, ∀ U, Tendsto U p atTop → ∀ k, JetRate p U id 0 k 0 f) : Core l f := by
  refine ⟨ha,?_⟩
  clear ha
  intro k
  induction k generalizing E with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using bound_of_all (f := f) (fun p hp U hu => h p hp U hu 0)
  | succ k ih =>
    have he p hp U hu j := (h p hp U hu (j+1)).2.2
    simp only [sub_zero] at he
    simpa only [norm_iteratedFDeriv_fderiv] using ih he

theorem slope (h : Core l f) : BoundedSlope l f := by
  obtain ⟨C,hC⟩ := h.bound 1
  simp only [norm_iteratedFDeriv_one] at hC
  exact ⟨h.analytic.mono fun _ hz => hz.differentiableAt,max C 0,le_max_right _ _,
    hC.mono fun _ ht => ht.trans (le_max_left _ _)⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem map (h : Core l f) (L : E →L[ℝ] G) : Core l (L ∘ f) :=
  of_rates (h.analytic.mono fun _ hz => (L.analyticAt _).comp hz)
    (fun _ hp _ hu _ => (h.rate (tendsto_id'.mpr hp) hu).linear hu L)

theorem add {v : X → E} (h : Core l f) (hv : Core l v) : Core l (fun x => f x + v x) :=
  of_rates ((h.analytic.and hv.analytic).mono fun _ hz => hz.1.add hz.2)
    (fun _ hp _ hu _ => (h.rate (tendsto_id'.mpr hp) hu).add (hv.rate (tendsto_id'.mpr hp) hu) hu)

theorem pair (h : Core l f) (hg : Core l g) : Core l (fun x => (f x,g x)) := by
  have he := (h.map (ContinuousLinearMap.inl ℝ E F)).add (hg.map (ContinuousLinearMap.inr ℝ E F))
  simpa using he

theorem smul {a : X → ℝ} (h : Core l a) (hf : Core l f) : Core l (fun z => a z • f z) := by
  apply of_rates ((h.analytic.and hf.analytic).mono fun _ hz => hz.1.smul hz.2)
  intro p hp U hu k
  have ht := (h.rate (k := k) (tendsto_id'.mpr hp) hu).bilin (hf.rate (tendsto_id'.mpr hp) hu) hu
    (ContinuousLinearMap.lsmul ℝ ℝ)
  rwa [zero_add] at ht

theorem along {q : Filter E} {g : E → F} (hg : Core q g) (L : X →L[ℝ] E) (hf : Core l f)
    (ht : Tendsto (fun z => L z + f z) l q) : Core l (g ∘ fun z => L z + f z) := by
  apply of_rates
  · filter_upwards [ht.eventually hg.analytic,hf.analytic] with z hz hf
    exact hz.comp_of_eq ((L.analyticAt _).add hf) rfl
  intro p hp U hu k
  exact rate_translate L hu (hf.rate (tendsto_id'.mpr hp) hu) (hg.rate (ht.mono_left hp) hu)

end Hilbert16.Insertion.Core
