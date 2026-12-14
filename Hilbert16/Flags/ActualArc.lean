module

public import Hilbert16.Flags.SimpleArc

@[expose] public section

/-! Continuation of a receding real root along a moving
ordinary path with negligible Taylor coefficients. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {u : ℝ}

def retract (z : ι → ℂ) : ι → ℝ := fun i => (z i).re

omit [Fintype ι] in
lemma retract_lift (x : ι → ℝ) : retract (lift x) = x := rfl

omit [Fintype ι] in
lemma lift_move (p w : ι → ℝ) (s : ℝ) : lift (p+s • w) = lift p + (s:ℂ) • lift w := by
  ext i
  simp [lift]

lemma coordinate_jet (ha : AnalyticAt ℂ φ u) (j : ℕ) (i : ι) :
    iteratedDeriv j (fun z => φ z i) (u:ℂ) = iteratedDeriv j φ (u:ℂ) i := by
  let e : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change iteratedDeriv j (e ∘ φ) _ = _
  rw [iteratedDeriv_eq_iteratedFDeriv,e.iteratedFDeriv_comp_left ha.contDiffAt le_rfl]
  rfl

lemma living_jet (ha : AnalyticAt ℂ φ u) (hr : ∀ᶠ t : ℝ in 𝓝 u,lift (retract (φ t)) = φ t) (j : ℕ) :
    lift (retract (iteratedDeriv j φ (u:ℂ))) = iteratedDeriv j φ (u:ℂ) := by
  funext i
  apply recover
  rw [← coordinate_jet ha j i]
  exact real_jet (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)
    (hr.mono fun _ he => (congrArg (fun w => (w i).im) he).symm) j

def prolong (φ : ℂ → ι → ℂ) (w : ι → ℂ) (g : ℂ → ℂ) (z : ℂ) := φ z + g z • w

lemma prolong_jet {g : ℂ → ℂ} (ha : AnalyticAt ℂ φ u) (hg : AnalyticAt ℂ g u) (w : ι → ℂ) (j : ℕ) :
    iteratedDeriv j (prolong φ w g) (u:ℂ) = iteratedDeriv j φ (u:ℂ) + iteratedDeriv j g (u:ℂ) • w := by
  have hp : AnalyticAt ℂ (prolong φ w g) u := ha.add (hg.smul analyticAt_const)
  funext i
  rw [← coordinate_jet hp j i,Pi.add_apply,Pi.smul_apply,← coordinate_jet ha j i]
  have hφ : AnalyticAt ℂ (fun z => φ z i) u := ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha
  have hw : AnalyticAt ℂ (fun z => g z*w i) u := hg.mul analyticAt_const
  change iteratedDeriv j ((fun z => φ z i)+(fun z => g z*w i)) (u:ℂ) = _
  rw [iteratedDeriv_add hφ.contDiffAt hw.contDiffAt,iteratedDeriv_mul_const_field]
  rfl

lemma prolong_root {w p : ι → ℝ} {H : ℂ × (ι → ℂ) → ℂ}
    (ha : AnalyticAt ℂ φ u) (hr : ∀ᶠ t : ℝ in 𝓝 u,lift (retract (φ t)) = φ t) (hv : φ u = lift p)
    (hf : AnalyticAt ℂ H ((u:ℂ),lift p)) (hz : H (u,lift p) = 0)
    (hs : ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (u,p),(H (z.1,lift z.2)).im = 0)
    (hd : fderiv ℂ H (u,lift p) (0,lift w) ≠ 0) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g u ∧ g u = 0 ∧ (∀ᶠ s : ℝ in 𝓝 u,(g s).im = 0) ∧
      ∀ᶠ z in 𝓝 (u:ℂ),H (z,prolong φ (lift w) g z) = 0 := by
  let J := fun x : ℂ × ℂ => (x.1,φ x.1+x.2 • lift w)
  have h₀ : J (u,0) = ((u:ℂ),lift p) := by simp [J,hv]
  have hj : AnalyticAt ℂ J ((u:ℂ),0) :=
    analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hp : AnalyticAt ℂ (H ∘ J) ((u:ℂ),0) := hf.comp_of_eq hj h₀
  have he : HasDerivAt (fun z : ℂ => J (u,z)) (0,lift w) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℂ) (u:ℂ)).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const (lift w)).const_add (φ u))
  have ht := hf.differentiableAt.hasFDerivAt
  rw [← h₀] at ht
  have hk := (ht.comp_hasDerivAt 0 he).deriv
  rw [h₀] at hk
  have hm : Tendsto (fun t : ℝ => retract (φ t)) (𝓝 u) (𝓝 p) := by
    have hc : Continuous (retract (ι := ι)) := by unfold retract;fun_prop
    have hh := (hc.continuousAt.tendsto.comp ha.continuousAt.tendsto).comp continuous_ofReal.continuousAt.tendsto
    rw [hv,retract_lift] at hh
    exact hh
  have hn : Tendsto (fun z : ℝ × ℝ => (z.1,retract (φ z.1)+z.2 • w)) (𝓝 (u,0)) (𝓝 (u,p)) := by
    have hj := (continuous_fst.tendsto (u,(0:ℝ))).prodMk_nhds
      ((hm.comp (continuous_fst.tendsto (u,(0:ℝ)))).add ((continuous_snd.tendsto (u,(0:ℝ))).smul_const w))
    simpa only [zero_smul,add_zero,comp_apply] using hj
  have hR : ∀ᶠ x : ℝ × ℝ in 𝓝 (u,0),((H ∘ J) (x.1,x.2)).im = 0 := by
    filter_upwards [hn.eventually hs,continuous_fst.continuousAt.eventually hr] with x hh hx
    rw [lift_move,hx] at hh
    exact hh
  obtain ⟨g,hg,ha,he,hr⟩ := simple_arc hp (by rw [comp_apply,h₀,hz]) (hk.symm ▸ hd) hR
  exact ⟨g,ha,hg,hr,he⟩

end Hilbert16.Flags.Complexify


