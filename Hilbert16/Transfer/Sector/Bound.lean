module

public import Hilbert16.Transfer.Sector.Segment
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Endpoint bounds on a damped segment. Continuity suffices
at the two ends. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}


lemma distance_bound {F : ℝ → ℂ} (hc : ContinuousOn F (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ u, HasDerivAt F u t ∧ ‖u‖ ≤ M) :
    ‖F 1-F 0‖ ≤ M := by
  have hm := (norm_nonneg _).trans (hd (1/2) (by norm_num)).choose_spec.2
  have hu {t s} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) : ‖F t - F s‖ ≤ M := by
    have hi (t) (ht : t ∈ Ioo (0:ℝ) 1) := (hd _ ht).choose_spec
    refine ((convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun t ht => (hi t ht).1.differentiableAt)
      (fun t ht => by rw [(hi t ht).1.deriv]; exact (hi t ht).2) hs ht).trans ?_
    apply mul_le_of_le_one_right hm
    rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have hy (t) (ht : t ∈ Icc (0:ℝ) 1) : (𝓝[Ioo (0:ℝ) 1] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by norm_num)]
    exact ht
  have := hy 1 ⟨zero_le_one,le_rfl⟩
  have := hy 0 ⟨le_rfl,zero_le_one⟩
  have hf (t) (ht : t ∈ Icc (0:ℝ) 1) := ((hc _ ht).mono Ioo_subset_Icc_self).tendsto
  refine le_of_tendsto ((hf 1 ⟨zero_le_one,le_rfl⟩).sub tendsto_const_nhds).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_of_tendsto (tendsto_const_nhds.sub (hf 0 ⟨le_rfl,zero_le_one⟩)).norm
    ((eventually_mem_nhdsWithin).mono fun _ hs => hu ht hs)

theorem damped_bound {F E : ℝ → ℂ} (hv : 0 ≤ v.re) (hc : ContinuousOn F (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (-v*F t+E t) t)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ‖E t‖ ≤ M) :
    ‖F 1-Complex.exp (-v)*F 0‖ ≤ M := by
  let U := fun t : ℝ => Complex.exp (v*((t:ℂ)-1))
  have hU (t : ℝ) : HasDerivAt U (U t*v) t :=
    (((ODE.ofReal_deriv t).sub_const 1).const_mul v).cexp.congr_deriv (by simp [U])
  have hh : ‖(U*F) 1-(U*F) 0‖ ≤ M := by
    refine distance_bound ((continuous_iff_continuousAt.mpr (fun t => (hU t).continuousAt)).continuousOn.mul hc)
      (fun t ht => ⟨U t*E t,((hU t).mul (hd t ht)).congr_deriv (by ring),?_⟩)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (he t ht)
    unfold U
    simp only [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,
      Complex.sub_im,Complex.ofReal_im,Complex.one_im,sub_self,mul_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr ht.2.le)
  simpa [U] using hh

end Hilbert16.Transfer.Sector

