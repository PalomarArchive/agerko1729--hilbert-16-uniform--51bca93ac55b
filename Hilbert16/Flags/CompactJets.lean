module

public import Hilbert16.Flags.TaylorWords
public import Hilbert16.Flags.Germ

@[expose] public section

/-!
# Composition of jet estimates in a compact analytic chart
-/

noncomputable section
open Filter Function Topology Set
namespace Hilbert16.Flags.JetRate
open Implicit
variable {ι : Type*} {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k : ℕ} {a : ℝ}
  {f : X → E} {g : E → F}

theorem compose (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k 0 f)
    (hg : JetRate l U (f ∘ x) 0 k a g) : JetRate l U x 0 k a (g ∘ f) := by
  induction k generalizing F a with
  | zero => exact hg
  | succ k ih =>
    have hh := (ih hf.lower hg.2.2).bilin hf.2.2 hU (ContinuousLinearMap.compL ℝ X E F)
    simp only [sub_zero,add_zero] at hh
    refine construct hg.1 ?_ (by rw [sub_zero]; exact hh)
    filter_upwards [hf.2.1,hg.2.1] with i hi hj
    have he := hi.self_of_nhds.continuousAt.eventually hj
    filter_upwards [hi,he] with z hz hw
    exact hw.hasFDerivAt.comp z hz.hasFDerivAt

theorem clm (hU : Tendsto U l atTop) (L : X →L[ℝ] E) (h : Rate l U 0 (L ∘ x)) :
    JetRate l U x 0 k 0 L := by
  cases k with
  | zero => exact h
  | succ k =>
    refine construct h (Eventually.of_forall fun _ => Eventually.of_forall fun _ => L.hasFDerivAt)
      ?_
    rw [sub_zero]
    exact const hU L

theorem compact [CompleteSpace E] (hU : Tendsto U l atTop) {K : Set X}
    (hK : IsCompact K) (hx : ∀ᶠ i in l, x i ∈ K)
    (hf : AnalyticOnNhd ℝ f K) : JetRate l U x 0 k 0 f := by
  have hv {Y : Type} [NormedAddCommGroup Y] {g : X → Y} (h : ContinuousOn g K) :
      Rate l U 0 (g ∘ x) := by
    obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn h
    exact Rate.bounded hU (hx.mono fun _ hi => hc _ hi)
  induction k generalizing E with
  | zero => exact hv hf.continuousOn
  | succ k ih =>
    refine ⟨hv hf.continuousOn,?_,?_⟩
    · filter_upwards [hx] with i hi
      exact (hf _ hi).eventually_analyticAt.mono fun _ h => h.differentiableAt
    · rw [sub_zero]
      exact ih fun y hy => (hf y hy).fderiv

theorem jets (hf : JetRate l U x 0 k a f) (ha : 0 ≤ a) :
    Jets l U a x x k f (fun _ => 0) := by
  induction k generalizing E with
  | zero => exact Compared.of_zero ha hf.value
  | succ k ih =>
    have hd := hf.2.2
    rw [sub_zero] at hd
    refine Jets.construct (Compared.of_zero ha hf.value) ?_ ?_ (ih hd)
    · exact hf.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z

theorem of_jets {y : ι → X} {h : X → E} (hh : Jets l U a x y k f h) :
    JetRate l U x 0 k 0 f := by
  induction k generalizing E with
  | zero => exact hh.value.left
  | succ k ih => exact ⟨hh.1.left,hh.2.1,by rw [sub_zero]; exact ih hh.2.2.2⟩

theorem of_comparison {h : X → E} (hh : Jets l U a x x k f h) :
    JetRate l U x 0 k a (fun z => f z - h z) := by
  induction k generalizing E with
  | zero => exact hh.value.diff
  | succ k ih =>
    refine construct hh.1.diff ?_ (by rw [sub_zero]; exact ih hh.2.2.2)
    filter_upwards [hh.2.1,hh.2.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact hz.hasFDerivAt.sub hw.hasFDerivAt

end Hilbert16.Flags.JetRate
