module

public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section

/-!
# The Phragmén–Lindelöf argument of §6.2

Domains may have curved sides. Only the left truncations need
be bounded. No conformal equivalence with a horizontal strip
is assumed. The barrier is the real part of a holomorphic function.
-/

noncomputable section
open Set Filter Complex Bornology
open scoped Topology

namespace Hilbert16.Maximum

variable {Ω : Set ℂ} {F W ψ : ℂ → ℂ} {C : ℝ}

def LeftBounded (Ω : Set ℂ) : Prop := ∀ R : ℝ, IsBounded (Ω ∩ re ⁻¹' Iio R)

theorem LeftBounded.mono (h : LeftBounded Ω) {U : Set ℂ} (hU : U ⊆ Ω) : LeftBounded U :=
  fun R => (h R).subset (inter_subset_inter_left _ hU)

theorem leftBounded_of_strip {b w : ℝ} (h : ∀ z ∈ Ω, b ≤ z.re ∧ |z.im| ≤ w) :
    LeftBounded Ω := by
  intro R
  refine ((Metric.isBounded_Icc b R).reProdIm (Metric.isBounded_Icc (-w) w)).subset ?_
  intro z hz
  exact ⟨⟨(h z hz.1).1, le_of_lt hz.2⟩, abs_le.mp (h z hz.1).2⟩

/-- Either boundary of a truncation lies on the original frontier
or the cutting line. -/
theorem frontier_cut {α : Type*} [TopologicalSpace α] (s t : Set α) :
    frontier (s ∩ t) ⊆ frontier s ∪ (s ∩ frontier t) := by
  intro z hz
  rcases frontier_inter_subset _ _ hz with ⟨h,_⟩ | ⟨h,h'⟩
  · exact Or.inl h
  · rw [closure_eq_self_union_frontier] at h
    exact h.elim (fun hv => Or.inr ⟨hv,h'⟩) Or.inl

theorem truncate (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C) (R : ℝ)
    (hr : ∀ z ∈ Ω, R ≤ z.re → ‖F z‖ ≤ C) (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  rcases le_or_gt R z.re with h | h
  · exact hr z hz h
  refine norm_le_of_forall_mem_frontier_norm_le (hΩ R) (hF.mono inter_subset_left)
    ?_ (subset_closure ⟨hz,h⟩)
  intro w hw
  rcases frontier_cut _ _ hw with h | ⟨h,he⟩
  · exact hb w h
  have he' := continuous_re.frontier_preimage_subset (Iio R) he
  rw [frontier_Iio] at he'
  exact hr w h (show w.re = R from he').ge

/-- The barrier dominates logarithmic growth on every sufficiently
far right vertical line, for every positive damping coefficient. -/
def Dominates (Ω : Set ℂ) (F W : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ b : ℝ, ∃ R : ℝ, ∀ z ∈ Ω, R ≤ z.re →
    ‖F z‖ ≤ Real.exp (δ * (W z).re + b)

theorem of_barrier (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hW : DiffContOnCl ℂ W Ω) (hw : ∀ z ∈ frontier Ω, 0 ≤ (W z).re)
    (hdom : Dominates Ω F W) (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hM
  have hpos := hC.trans_lt hM
  let H := fun (δ : ℝ) (w : ℂ) => F w * exp (-(δ : ℂ) * W w)
  have hd (δ : ℝ) : DiffContOnCl ℂ (H δ) Ω :=
    ⟨hF.differentiableOn.mul ((hW.differentiableOn.const_mul _).cexp),
      hF.continuousOn.mul ((continuousOn_const.mul hW.continuousOn).cexp)⟩
  have he (δ : ℝ) (w : ℂ) : ‖H δ w‖ = ‖F w‖ * Real.exp (-(δ * (W w).re)) := by
    simp [H, norm_exp, mul_re]
  have hl (δ : ℝ) (hδ : 0 < δ) : ‖H δ z‖ ≤ M := by
    obtain ⟨R,hR⟩ := hdom δ hδ (Real.log M)
    refine truncate hΩ (hd δ) ?_ R ?_ z hz
    · intro w wh
      rw [he]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((hb w wh).trans hM.le)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (hw w wh)))
    · intro w wh hu
      rw [he]
      calc
        _ ≤ Real.exp (δ * (W w).re + Real.log M) * Real.exp (-(δ * (W w).re)) :=
          mul_le_mul_of_nonneg_right (hR w wh hu) (Real.exp_pos _).le
        _ = M := by rw [← Real.exp_add, add_assoc, add_neg_cancel_comm_assoc, Real.exp_log hpos]
  have ht : Continuous (fun δ : ℝ => ‖H δ z‖) := by unfold H; fun_prop
  have hlim : Tendsto (fun δ : ℝ => ‖H δ z‖) (𝓝[>] 0) (𝓝 ‖F z‖) := by
    simpa [H] using (ht.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin hl)

/-- Uniform escape of the real part of the logarithmic coordinate. -/
def Escapes (Ω : Set ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, ∃ R : ℝ, ∀ z ∈ Ω, R ≤ z.re → t ≤ (ψ z).re

theorem Escapes.mono (h : Escapes Ω ψ) {U : Set ℂ} (hU : U ⊆ Ω) : Escapes U ψ :=
  fun t => let ⟨R,hR⟩ := h t; ⟨R,fun z hz => hR z (hU hz)⟩

private theorem exp_dominates {a b d : ℝ} (hb : 0 ≤ b) (hab : b < a) (hd : 0 < d)
    (A B : ℝ) : ∀ᶠ x : ℝ in atTop, A * Real.exp (b*x) + B ≤ d * Real.exp (a*x) := by
  have h : Tendsto (fun x : ℝ => d * Real.exp ((a-b)*x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hab))).const_mul_atTop hd
  filter_upwards [eventually_ge_atTop 0,h.eventually (eventually_ge_atTop (A+|B|))] with x hx he
  have h1 := Real.one_le_exp (mul_nonneg hb hx)
  have hB : B ≤ |B| * Real.exp (b*x) :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) h1)
  calc
    _ ≤ (A + |B|) * Real.exp (b*x) := by rw [add_mul]; exact add_le_add_right hB _
    _ ≤ (d * Real.exp ((a-b)*x)) * Real.exp (b*x) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, sub_mul, sub_add_cancel]

def exponentialBarrier (ψ : ℂ → ℂ) (a θ : ℝ) (z : ℂ) : ℂ :=
  exp ((a : ℂ) * (ψ z - (θ : ℂ) * I))

theorem exponentialBarrier_re (a θ : ℝ) (z : ℂ) :
    (exponentialBarrier ψ a θ z).re =
      Real.exp (a * (ψ z).re) * Real.cos (a * ((ψ z).im - θ)) := by
  simp [exponentialBarrier, exp_re, mul_re, mul_im]

/-- An exponential barrier with a strict angular margin dominates
growth of strictly smaller order. -/
theorem exponential (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hψ : DiffContOnCl ℂ ψ Ω) (hx : Escapes Ω ψ)
    {a b θ φ A B : ℝ} (hb : 0 ≤ b) (hba : b < a) (hφ : 0 ≤ φ) (hφ' : φ < Real.pi/2)
    (hang : ∀ z ∈ closure Ω, |a * ((ψ z).im - θ)| ≤ φ)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (b * (ψ z).re) + B))
    (hC : 0 ≤ C) (hbd : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  let W := exponentialBarrier ψ a θ
  have hd : DiffContOnCl ℂ W Ω :=
    ⟨((hψ.differentiableOn.sub_const _).const_mul _).cexp,
      (continuousOn_const.mul (hψ.continuousOn.sub continuousOn_const)).cexp⟩
  have hp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  have hw (w : ℂ) (hw : w ∈ closure Ω) : Real.cos φ * Real.exp (a * (ψ w).re) ≤ (W w).re := by
    rw [show W = exponentialBarrier ψ a θ from rfl, exponentialBarrier_re, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← Real.cos_abs (a * _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hang w hw)
  refine of_barrier hΩ hF hd (fun w hw' => (mul_nonneg hp.le (Real.exp_pos _).le).trans
    (hw w (frontier_subset_closure hw'))) ?_ hC hbd z hz
  intro δ hδ c
  obtain ⟨r,hr⟩ := eventually_atTop.mp (exp_dominates hb hba (mul_pos hδ hp) A (B-c))
  obtain ⟨R,hR⟩ := hx r
  refine ⟨R,fun w wh hu => (hg w wh).trans (Real.exp_le_exp.mpr ?_)⟩
  have h₁ := hr _ (hR w wh hu)
  have h₂ := mul_le_mul_of_nonneg_left (hw w (subset_closure wh)) hδ.le
  linarith

end Hilbert16.Maximum
