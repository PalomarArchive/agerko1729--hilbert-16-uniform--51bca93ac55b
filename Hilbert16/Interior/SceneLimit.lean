module

public import Hilbert16.Interior.SceneReal

@[expose] public section

/-! # Finite and reciprocal limits in a comparison of scales -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene

variable {X E : Type} {F : Ultrafilter X} [NormedAddCommGroup E] {f : X → E}

theorem bounded_limit [ProperSpace E] {B : ℝ} (hf : ∀ᶠ x in F, ‖f x‖ ≤ B) :
    ∃ a, Tendsto f F (𝓝 a) := by
  have hm : Metric.closedBall 0 B ∈ F.map f := by
    change ∀ᶠ x in F, dist (f x) 0 ≤ B
    simpa only [dist_zero_right] using hf
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  exact ⟨w,hw⟩

theorem limit_bound {a : E} (hf : Tendsto f F (𝓝 a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in F, ‖f x‖ ≤ B :=
  ⟨‖a‖+1,by positivity,(hf.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

theorem not_small (hf : ¬ Tendsto f F (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in F, c ≤ ‖f x‖ := by
  rw [Metric.tendsto_nhds] at hf
  simp only [dist_zero_right,not_forall] at hf
  obtain ⟨c,hc,he⟩ := hf
  exact ⟨c,hc,(Ultrafilter.eventually_not.mpr he).mono fun _ h => le_of_not_gt h⟩

theorem reciprocal_limit {K : Type} [NormedField K] [ProperSpace K] {g : X → K}
    (hg : ¬ Tendsto g F (𝓝 0)) :
    (∀ᶠ x in F, g x ≠ 0) ∧ ∃ a, Tendsto (fun x => (g x)⁻¹) F (𝓝 a) := by
  obtain ⟨c,hc,hg⟩ := not_small hg
  refine ⟨hg.mono (fun _ h => norm_pos_iff.mp (hc.trans_le h)),bounded_limit (B := c⁻¹) ?_⟩
  filter_upwards [hg] with x h
  rw [norm_inv]
  gcongr

theorem finite_choice {ι : Type} [Fintype ι] {P : X → ι → Prop}
    (he : ∀ᶠ x in F, ∃ i, P x i) : ∃ i, ∀ᶠ x in F, P x i := by
  by_contra hn
  have hi (i : ι) : ∀ᶠ x in F, ¬ P x i := Ultrafilter.eventually_not.mpr (fun h => hn ⟨i,h⟩)
  obtain ⟨x,⟨i,h⟩,hh⟩ := (he.and (eventually_all.mpr hi)).exists
  exact hh i h

theorem eventually_max {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → X → ℝ) :
    ∃ i, ∀ᶠ x in F, ∀ j, g j x ≤ g i x := by
  refine finite_choice (.of_forall fun x => ?_)
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => g j x) Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

end Hilbert16.Interior.Scene

