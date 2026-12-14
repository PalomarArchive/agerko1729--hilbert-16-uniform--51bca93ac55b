module

public import Hilbert16.Flags.TestBranch

@[expose] public section

/-! The scalar prescription depends on the field along
the arc and the Taylor jet of its real solution. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.BandRoot
variable (H : ℂ × ℂ → ℂ) (d : ℕ)

def seam (u : ℝ) := nearestZero (fun s : ℝ => (H (u,s)).re)

def along (u : ℝ) : ℂ := seam H u

def seed (z : ℂ) := along H z.re + ∑ j : Fin (d+2),
  TrialSegment.divided (j.val+1) z.im • (Complex.I^(j.val+1) * iteratedDeriv (j.val+1) (along H) z.re)

def solve (z : ℂ) := seed H 3 z + nearestZero (fun s => H (z,seed H 3 z+s))

lemma seed_axis (u : ℝ) : seed H d u = along H u := by
  simp [seed,TrialSegment.divided]

lemma solve_axis (u : ℝ) (hz : H (u,along H u) = 0) : solve H u = along H u := by
  have he : nearestZero (fun s => H (u,along H u+s)) = 0 :=
    nearestZero_eq (r := 0) (by simp) (by simpa) (fun y hy _ => norm_le_zero_iff.mp hy)
  rw [solve,seed_axis,he,add_zero]

structure Germ (g : ℂ → ℂ) (u : ℝ) : Prop where
  analytic : AnalyticAt ℂ g u
  agrees : along H =ᶠ[𝓝 u] g ∘ ofReal
  zeros : ∀ᶠ z in 𝓝 (u:ℂ), H (z,g z) = 0

variable {H} {g : ℂ → ℂ} {u : ℝ}
namespace Germ
variable (h : Germ H g u)
include h

lemma regular : AnalyticAt ℝ (along H) u :=
  ((h.analytic.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt u)).congr h.agrees.symm

lemma agrees_on : solve H ∘ ofReal =ᶠ[𝓝 u] along H := by
  filter_upwards [h.agrees, continuous_ofReal.continuousAt.eventually h.zeros] with t he hz
  exact solve_axis H t (by rw [he];exact hz)

lemma jet (j : ℕ) : iteratedDeriv j (along H) u = iteratedDeriv j g (u:ℂ) := by
  rw [h.agrees.iteratedDeriv_eq,iteratedDeriv_line (s := ofReal) (e := 1) (fun _ => ofRealCLM.hasDerivAt) h.analytic,one_pow,one_mul]

lemma jet_regular (j : ℕ) : AnalyticAt ℝ (iteratedDeriv j (along H)) u := by
  induction j with
  | zero => rw [iteratedDeriv_zero];exact h.regular
  | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv

lemma continuous_seed {z : ℂ} (hu : z.re = u) : ContinuousAt (seed H d) z := by
  subst u
  refine (h.regular.continuousAt.comp continuous_re.continuousAt).add (tendsto_finsetSum _ (fun j _ => ?_))
  exact ((continuous_im.continuousAt.pow _).div_const _).smul
    (continuousAt_const.mul ((h.jet_regular _).continuousAt.comp continuous_re.continuousAt))

end Germ

def Safe (H : ℂ × ℂ → ℂ) (z : ℂ) :=
  dist (solve H z) (seed H 3 z) ≤ |z.im|^4/2 ∧ H (z,solve H z) = 0 ∧
    ∀ t,dist t (seed H 3 z) ≤ |z.im|^4 → H (z,t) = 0 → t = solve H z

theorem Germ.holomorphic {z : ℂ} (h : Germ H g z.re) (ha : AnalyticAt ℂ H (z,solve H z))
    (hd : deriv (fun t => H (z,t)) (solve H z) ≠ 0) (hs : ∀ᶠ s in 𝓝 z,Safe H s) :
    AnalyticAt ℂ (solve H) z :=
  trial_analytic ha hd (h.continuous_seed 3 rfl) (continuous_im.continuousAt.abs.pow 4) hs

end Hilbert16.Flags.BandRoot


