module

public import Hilbert16.Interior.BaseDegree

@[expose] public section

/-! # Simultaneous analytic profiles and normalized coefficient vectors -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base

variable {α X : Type} {F : Setting α X}

theorem Germ.pi {ι : Type} [Fintype ι] {z : X → ι → ℂ} {w : ι → ℂ}
    (h : ∀ i, Germ F (fun x => z x i) (w i)) : Germ F z w := by
  unfold Germ at h
  choose κ inst t p f ht hf he hx using h
  let (i : ι) : Fintype (κ i) := inst i
  let J := Σ i, κ i
  let a : J → Term α := fun j => t j.1 j.2
  let b : J → ℂ := fun j => p j.1 j.2
  let u (i : ι) (y : J → ℂ) (k : κ i) := y ⟨i,k⟩
  have hu (i : ι) : AnalyticAt ℝ (u i) b := AnalyticAt.pi fun k =>
    (ContinuousLinearMap.proj (⟨i,k⟩ : J) : (J → ℂ) →L[ℝ] ℂ).analyticAt _
  refine ⟨J,inferInstance,a,b,fun y i => f i (u i y),?_,?_,funext he,?_⟩
  · exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (ht j.1) j.2
  · exact AnalyticAt.pi fun i => (show AnalyticAt ℝ (f i) (u i b) from hf i).comp (hu i)
  exact (eventually_all.mpr hx).mono fun _ h => funext h

variable {m : ℕ}
open Scalar

theorem unit_form {z : X → Coeff m} (hz : ∀ i, Form F (fun x => z x i)) :
    ∃ w, Germ F (fun x => unit (z x)) w := by
  have hm : ∀ᶠ x in F.filter, ∃ i, ‖z x i‖ = ‖z x‖ := by
    refine .of_forall fun x => ?_
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z x i‖) Finset.univ_nonempty
    exact ⟨i,le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j => hi j (Finset.mem_univ _))⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hm
  have hn : Form F (fun x => (‖z x‖:ℂ)) := (hz i).norm.congr (hi.mono fun _ h => congrArg _ h)
  have h (j : Fin (m+1)) : ∃ w, Germ F (fun x => unit (z x) j) w := by
    have ha : Form F (fun x => unit (z x) j) := hn.inv.mul (hz j)
    refine ha.bounded (C := 1) (.of_forall fun x => ?_)
    by_cases he : z x = 0
    · simp [he,unit]
    exact (norm_le_pi_norm _ _).trans_eq (unit_norm he)
  choose w hw using h
  exact ⟨w,Germ.pi hw⟩

theorem scale_form {z : X → Coeff m} (hz : ∀ i, Form F (fun x => z x i)) (i j : Fin (m+1)) :
    Form F (fun x => (rootScale (z x) i j:ℂ)) := by
  simpa [power,rootScale,norm_div] using ((hz i).div (hz j)).absPower ((j.val-i.val:ℕ):ℚ)⁻¹

theorem patch_form {a : X → Coeff m} {c z : X → ℂ} (hc : Form F c)
    (ha : ∀ i, Form F (fun x => shift (a x) (c x) i)) {s : X → ℝ}
    (hs : Form F (fun x => (s x:ℂ))) {δ : ℝ}
    (R : RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ)
    (hg : ∀ᶠ x in F.filter, ‖z x-c x‖ ≤ ‖z x‖ ∧ 0 < s x ∧ s x ≤ (m+1:ℕ)*‖z x-c x‖ ∧
      (framed (a x) (c x) (s x),change (z x) (c x) (s x)) ∈ R.inside ∧
      z x = c x+s x*R.root (framed (a x) (c x) (s x))) : Form F z := by
  let u := fun x => framed (a x) (c x) (s x)
  obtain ⟨w,hw⟩ : ∃ w, Germ F u w :=
    unit_form (z := fun x => dilate (shift (a x) (c x)) (s x)) (fun i => (ha i).mul (hs.pow i.val))
  have he : w ∈ Metric.closedBall R.center.1 R.radius := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hw.limit ?_
    filter_upwards [hg] with x hx
    have hh := hx.2.2.2.1
    rw [RootPatch.inside,Metric.mem_ball,Prod.dist_eq] at hh
    exact ((le_max_left ..).trans hh.le).trans (half_le_self R.positive.le)
  have hr := hw.comp ((R.analytic w he).restrictScalars (𝕜 := ℝ))
  refine (hc.noncancel hs hr (C := (m+1:ℕ)+2) ?_).congr (hg.mono fun _ h => h.2.2.2.2.symm)
  filter_upwards [hg] with x hx
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hx
  rw [← h₄,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₂]
  have ht := norm_sub_le (z x) (z x-c x)
  rw [sub_sub_cancel] at ht
  have hp : (0:ℝ) ≤ (m+1:ℕ) := by positivity
  exact max_le (by nlinarith [norm_nonneg (z x)]) (by nlinarith [norm_nonneg (z x)])

end Hilbert16.Interior.Base
