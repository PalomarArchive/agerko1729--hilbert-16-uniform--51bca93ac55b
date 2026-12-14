module

public import Hilbert16.Flags.JetLossGraph
public import Hilbert16.Flags.JetLossProduct
public import Hilbert16.Flags.TestBranch

@[expose] public section

/-! Passage from complex derivatives to real jets of
a holomorphic arc. -/

noncomputable section
open Function Filter Set Topology Metric Complex
namespace Hilbert16.Flags.ExpJets
variable {α X E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {N : ℕ}

lemma right_linear (P : X →L[ℝ] E) {f : α → E → F}
    (h : ExpJets l V N f (P ∘ x)) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a => f a ∘ P) x := by
  obtain ⟨B,hB,hb⟩ := ((centered_id (x:=x) (N:=N) hv).linear hv P).common hv
  refine ((h.loss hv).comp_with (x:=x) (f:=fun _ => ⇑P) (.of_forall fun _ => P.contDiff.contDiffAt) hv hB ?_).unweighted
  filter_upwards [hb] with a hb k hk hN
  rw [← Transfer.Gevrey.jet_sub_const (P.contDiff.contDiffAt (n:=N)) hN (by omega) (P (x a))]
  simpa only [comp_def,map_sub] using hb k hN

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] {f : ℂ → E} {z : ℂ}

lemma real_complex (hf : AnalyticAt ℂ f z) (k : ℕ) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ ‖iteratedDeriv k f z‖ := by
  induction k generalizing f with
  | zero => rw [norm_iteratedFDeriv_zero,iteratedDeriv_zero]
  | succ k ih =>
    let A : E →L[ℝ] ℂ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℂ).flip
    have hA : ‖A‖ ≤ 1 := by
      refine A.opNorm_le_bound zero_le_one fun v => ?_
      rw [one_mul]
      refine (A v).opNorm_le_bound (norm_nonneg _) fun u => ?_
      change ‖u • v‖ ≤ _
      rw [norm_smul,mul_comm]
    have he : fderiv ℝ f =ᶠ[𝓝 z] A ∘ deriv f := by
      filter_upwards [hf.eventually_analyticAt] with w hw
      ext v
      rw [hw.differentiableAt.fderiv_restrictScalars ℝ]
      change fderiv ℂ f w v = v • deriv f w
      rw [fderiv_eq_smul_deriv]
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedDeriv_succ']
    have h := A.norm_iteratedFDeriv_comp_left (hf.deriv.restrictScalars.contDiffAt (n:=k)) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans (ih hf.deriv)

lemma disc {u : α → ℂ} {f : α → ℂ → E} {r M : ℝ} (hv : Tendsto V l atTop) (hr : 0 < r)
    (h : ∀ᶠ a in l,∀ z ∈ closedBall (u a) r,AnalyticAt ℂ (f a) z ∧ ‖f a z‖ ≤ M) :
    ExpJets l V N f u := by
  refine ⟨h.mono (fun _ h => (h _ (mem_closedBall_self hr.le)).1.restrictScalars.contDiffAt),fun k _ => ?_⟩
  apply ExpBound.bounded hv (B:=(k.factorial:ℝ)*M/r^k)
  filter_upwards [h] with a h
  have hg : DiffContOnCl ℂ (f a) (ball (u a) r) :=
    ⟨fun _ hx => (h _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt,
      fun _ hx => (h _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
  exact (real_complex (h _ (mem_closedBall_self hr.le)).1 k).trans
    (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hg (fun _ hx => (h _ (sphere_subset_closedBall hx)).2))

end Hilbert16.Flags.ExpJets



