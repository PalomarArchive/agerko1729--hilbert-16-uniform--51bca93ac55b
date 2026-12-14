module

public import Hilbert16.Interior.PoleSplit
public import Hilbert16.Interior.BiTerm

@[expose] public section

/-!
# Independent analytic expression on a far annulus (§12.19)

The formula depends only on the degree, center label,
dominant term and pole orientations. No cutoff enters it.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base

structure Choice (m : ℕ) where
  ray : Ray m
  degree : Fin (m+1)
  dominant : Fin (m+1)
  large : Fin (m+1) → Bool
  deriving Fintype

namespace Choice

variable {m : ℕ} (F : Choice m)
abbrev Input (m : ℕ) := (Signal m → ℂ) × Coeff m × Coeff m

def defaultAt (m : ℕ) : Input m := (1,0,0)

def top (w : Input m) :=
  ∑ j, (if j = F.dominant then 1 else w.2.1 j) * w.1 (.num F.ray j)

def localPole (w : Input m) (j : Fin (m+1)) :=
  if F.large j then w.1 (.pole F.ray j)-w.2.2 j else 1-w.2.2 j*w.1 (.pole F.ray j)

def bottom (w : Input m) :=
  w.1 (.leading F.degree) * ∏ j : Fin F.degree.val, F.localPole w (index F.degree j)

def shape (w : Input m) := F.top w / F.bottom w

def velocity (w : Input m) : Input m :=
  (0,fun j => ((j.val:ℂ)-(F.dominant.val:ℂ))*w.2.1 j,fun j => if F.large j then w.2.2 j else -w.2.2 j)

def variation (w : Input m) := fderiv ℂ F.shape w (F.velocity w)

@[simp] theorem base_top : F.top (defaultAt m) = 1 := by simp [top,defaultAt]

@[simp] theorem base_bottom : F.bottom (defaultAt m) = 1 := by simp [bottom,localPole,defaultAt]

@[simp] theorem base_shape : F.shape (defaultAt m) = 1 := by simp [shape]

@[simp] theorem base_velocity : F.velocity (defaultAt m) = 0 := by ext <;> simp [velocity,defaultAt]

@[simp] theorem base_variation : F.variation (defaultAt m) = 0 := by simp [variation]

theorem analytic_top (p : Input m) : AnalyticAt ℂ F.top p := by
  refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.mul ?_ ?_
  · split
    · exact analyticAt_const
    exact (analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd)) j
  exact (analyticAt_pi_iff.mp analyticAt_fst) _

theorem analytic_pole (p : Input m) (j : Fin (m+1)) :
    AnalyticAt ℂ (fun w => F.localPole w j) p := by
  have h₁ : AnalyticAt ℂ (fun w : Input m => w.1 (.pole F.ray j)) p :=
    (analyticAt_pi_iff.mp analyticAt_fst) _
  have h₂ : AnalyticAt ℂ (fun w : Input m => w.2.2 j) p :=
    (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd)) j
  unfold localPole
  split
  · exact h₁.sub h₂
  exact analyticAt_const.sub (h₂.mul h₁)

theorem analytic_bottom (p : Input m) : AnalyticAt ℂ F.bottom p :=
  ((analyticAt_pi_iff.mp (show AnalyticAt ℂ Prod.fst p from analyticAt_fst)) (Signal.leading F.degree)).mul
    (Finset.analyticAt_fun_prod _ fun _ _ => F.analytic_pole p _)

theorem analytic_shape {p : Input m} (h : F.bottom p ≠ 0) : AnalyticAt ℂ F.shape p :=
  (F.analytic_top p).div (F.analytic_bottom p) h

theorem flow : Continuous F.velocity := by
  unfold velocity
  refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk (continuous_pi fun j => ?_))
  · fun_prop
  split <;> fun_prop

theorem continuous_variation {p : Input m} (h : F.bottom p ≠ 0) : ContinuousAt F.variation p :=
  (F.analytic_shape h).fderiv.continuousAt.clm_apply F.flow.continuousAt

theorem uniform_shape (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (F : Choice m) (p : Input m), p ∈ closedBall (defaultAt m) δ →
      F.bottom p ≠ 0 ∧ AnalyticAt ℂ F.shape p ∧ ‖F.shape p-1‖ < ε ∧ ‖F.variation p‖ < ε := by
  have h : ∀ᶠ p in 𝓝 (defaultAt m), ∀ F : Choice m,
      F.bottom p ≠ 0 ∧ AnalyticAt ℂ F.shape p ∧ ‖F.shape p-1‖ < ε ∧ ‖F.variation p‖ < ε := by
    refine eventually_all.mpr fun F => ?_
    have hn : F.bottom (defaultAt m) ≠ 0 := by simp
    have hh := (F.analytic_bottom _).continuousAt.eventually_ne hn
    have h₁ := ((F.analytic_shape hn).continuousAt.sub (continuousAt_const (y := (1:ℂ)))).norm
    have h₂ := (F.continuous_variation hn).norm
    filter_upwards [hh,h₁.eventually_lt_const (by simpa using he),h₂.eventually_lt_const (by simpa using he)]
      with p hn hu hv
    exact ⟨hn,F.analytic_shape hn,hu,hv⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,half_pos hr,fun F p hp => h (closedBall_subset_ball (half_lt_self hr) hp) F⟩

end Choice
end Hilbert16.Interior.Poles
