module

public import Hilbert16.Flags.CompactJets
public import Hilbert16.Reexpansion.Comparison

@[expose] public section

/-! Differentiation of a bounded analytic core with respect to all
inputs, before restricting the points to a thin region. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Implicit

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type*} {l : Filter X} {p : Filter ι} {x : ι → X} {U : ι → ℝ}
  {f : X → E} {k : ℕ}

structure Core (l : Filter X) (f : X → E) : Prop where
  analytic : ∀ᶠ z in l, AnalyticAt ℝ f z
  bound : ∀ k, ∃ C : ℝ, ∀ᶠ z in l, ‖iteratedFDeriv ℝ k f z‖ ≤ C

namespace Core

theorem value (h : Core l f) : ∃ C, ∀ᶠ z in l, ‖f z‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0

theorem diff [CompleteSpace E] (h : Core l f) : Core l (fderiv ℝ f) := by
  refine ⟨h.analytic.mono fun _ hz => hz.fderiv,fun k => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using h.bound (k+1)

theorem rate [CompleteSpace E] (h : Core l f) (hx : Tendsto x p l) (hu : Tendsto U p atTop) :
    JetRate p U x 0 k 0 f := by
  induction k generalizing E with
  | zero =>
    obtain ⟨C,hc⟩ := h.value
    exact Rate.bounded hu (hx.eventually hc)
  | succ k ih =>
    refine ⟨(ih h).value,?_,by rw [sub_zero]; exact ih h.diff⟩
    exact (hx.eventually h.analytic).mono fun _ hv => hv.eventually_analyticAt.mono fun _ hz => hz.differentiableAt

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem tower [CompleteSpace E] {S : Reexpansion.Segment F X E} (h : Core l S.leaf)
    (hx : Tendsto x p l) (hu : Tendsto U p atTop) (n : ℕ) : JetRate p U x 0 k 0 (S.derivative n) := by
  induction n generalizing k with
  | zero => exact h.rate hx hu
  | succ n ih =>
    have he := (ih (k := k+1)).2.2
    rw [sub_zero] at he
    exact he.linear hu (ContinuousLinearMap.apply ℝ E S.direction)

end Core

theorem rate_comp {g : E → F} {a : ℝ} (hu : Tendsto U p atTop)
    (hd : NearDiff p x f) (he : JetRate p U x 0 k 0 (fderiv ℝ f))
    (hg : JetRate p U (f ∘ x) 0 k a g) : JetRate p U x 0 k a (g ∘ f) := by
  induction k generalizing F a with
  | zero => exact hg
  | succ k ih =>
    have ht := (ih he.lower hg.2.2).bilin he.lower hu (ContinuousLinearMap.compL ℝ X E F)
    rw [add_zero] at ht
    refine JetRate.construct hg.1 ?_ ht
    filter_upwards [hd,hg.2.1] with i hi hj
    filter_upwards [hi,hi.self_of_nhds.continuousAt.eventually hj] with z hz hw
    exact hw.hasFDerivAt.comp z hz.hasFDerivAt

theorem rate_translate {g : E → F} {a : ℝ} (L : X →L[ℝ] E) (hu : Tendsto U p atTop)
    (hf : JetRate p U x 0 (k+1) 0 f)
    (hg : JetRate p U ((fun z => L z + f z) ∘ x) 0 k a g) :
    JetRate p U x 0 k a (g ∘ fun z => L z + f z) := by
  have hd : ∀ᶠ i in p, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (fun w => L w + f w) (L + fderiv ℝ f z) z :=
    hf.2.1.mono fun _ hi => hi.mono fun _ h => L.hasFDerivAt.add h.hasFDerivAt
  have ht := hf.2.2
  rw [sub_zero] at ht
  exact rate_comp hu (NearDiff.has hd).1 (((JetRate.const hu L).add ht hu).congr (NearDiff.has hd).2) hg

end Hilbert16.Insertion
