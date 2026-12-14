module

public import Hilbert16.Flags.CompactJet
public import Hilbert16.Dbar

@[expose] public section

/-! Averaging a compact family commutes with ∂/∂z̄. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.CompactJet
variable {E F : Type} [NormedAddCommGroup F] {S : Set F} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ)

def pool (S : Set F) (f : F → ℂ) : C(S,ℂ) :=
  ODE.substitute f ⟨Subtype.val,continuous_subtype_val⟩

omit [CompactSpace S] in
lemma pool_eq {f : F → ℂ} (v : C(S,ℂ)) (hv : ∀ t : S, f t.val = v t) : pool S f = v := by
  have hc : Continuous (fun t : S => f t.val) := v.continuous.congr fun t => (hv t).symm
  unfold pool ODE.substitute
  split
  swap; contradiction
  exact ContinuousMap.ext hv

omit [CompactSpace S] in
@[simp] lemma pool_zero : pool S 0 = 0 := pool_eq _ fun _ => rfl

def mean (f : F → ℂ) := M (pool S f)

omit [CompactSpace S] in
@[simp] lemma mean_zero : mean M 0 = 0 := by simp [mean]

lemma mean_norm {v : C(S,ℂ)} {a : ℝ} (ha : 0 ≤ a) (h : ∀ t, ‖v t‖ ≤ a) :
    ‖M v‖ ≤ Real.exp ‖M‖ * a :=
  (M.le_opNorm v).trans (mul_le_mul (by linarith [Real.add_one_le_exp ‖M‖])
    ((v.norm_le ha).mpr h) (norm_nonneg _) (Real.exp_pos _).le)

lemma max_norm [Nonempty S] (v : C(S,ℂ)) : ∃ t, ‖M v‖ ≤ Real.exp ‖M‖ * ‖v t‖ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty v.continuous.norm.continuousOn
  exact ⟨t,mean_norm M (norm_nonneg _) (fun u => ht (mem_univ u))⟩

variable [NormedAddCommGroup E]

omit [CompactSpace S] in
lemma pool_bundle (f : E × F → ℂ) (x : E) : pool S (fun t => f (x,t)) = bundle S f x := rfl

lemma analytic_mean [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E × F → ℂ} {x : E}
    (h : ∀ t ∈ S, AnalyticAt ℂ f (x,t)) :
    AnalyticAt ℂ (fun w => mean M (fun t => f (w,t))) x :=
  (M.analyticAt _).comp (analytic S h)

lemma smooth_mean [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E × F → ℂ} {x : E}
    (h : ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)) :
    ContDiffAt ℝ 1 (fun w => mean M (fun t => f (w,t))) x :=
  (M.restrictScalars ℝ).contDiff.contDiffAt.comp x (smooth S h)

open CauchyGreen
lemma dbar_mean [NormedSpace ℝ F] {f : ℂ × F → ℂ} {x : ℂ}
    (h : ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)) :
    ∃ v : C(S,ℂ), dbar (fun w => mean M (fun t => f (w,t))) x = M v ∧
      ∀ t : S, v t = dbar (fun w => f (w,t.val)) x := by
  let D := diff S f x
  refine ⟨(2:ℂ)⁻¹ • (D 1 + Complex.I • D Complex.I),?_,?_⟩
  · have hd := ((M.restrictScalars ℝ).hasFDerivAt.comp x (derivative S h)).fderiv
    change fderiv ℝ (fun w => mean M (fun t => f (w,t))) x = _ at hd
    unfold dbar
    rw [hd,map_smul,map_add,map_smul]
    change (M (D 1)+Complex.I*M (D Complex.I))/2 = 2⁻¹*(M (D 1)+Complex.I*M (D Complex.I))
    ring
  intro t
  have hu := ((h t.val t.property).differentiableAt one_ne_zero).hasFDerivAt
  have hd := (HasFDerivAt.comp (f := fun w => (w,t.val)) x hu
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t.val x))).fderiv
  change fderiv ℝ (fun w => f (w,t.val)) x = _ at hd
  unfold dbar
  rw [hd]
  change (2:ℂ)⁻¹*(D 1 t+Complex.I*D Complex.I t) =
    (fderiv ℝ f (x,t.val) (1,0)+Complex.I*fderiv ℝ f (x,t.val) (Complex.I,0))/2
  unfold D
  rw [diff_apply S h,diff_apply S h]
  ring

end Hilbert16.Transfer.CompactJet


