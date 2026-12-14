module

public import Hilbert16.Flags.TrialDiscs

@[expose] public section

/-! Derivatives on a trial disc include the entire
response of each dependent scale. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (v : Y)

def trialPoint (w : Point n Y) (t : ℂ) := L.rebuild bg (w + t • (0,v))
def trialField (F : Point n Y → ℂ) (w : Point n Y) (t : ℂ) := F (L.trialPoint bg v w t)

lemma joint_trial (a : α) (z : ℂ) (y : Y) (t : ℂ) :
    L.trialPoint bg v (L.jointPoint bg a (z,y)) t = L.jointPoint bg a (z,y+t • v) := by
  have he : L.jointPoint bg a (z,y)+t • (0,v) = ((L.jointPoint bg a (z,y)).1,y+t • v) :=
    Prod.ext (by simp) rfl
  rw [trialPoint,he,L.joint_rebuild]

lemma trial_deriv {F : Point n Y → ℂ} {w : Point n Y} {t : ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg v w t).2)
    (hF : AnalyticAt ℂ F (L.trialPoint bg v w t)) :
    HasDerivAt (L.trialField bg v F w) (L.forced bg (0,v) F (L.trialPoint bg v w t)) t := by
  let p : Point n Y := w+t • (0,v)
  change ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2 at hg
  change AnalyticAt ℂ F (L.rebuild bg p) at hF
  have ha := hF.comp (L.rebuild_analytic bg hg)
  have hh := ((hasDerivAt_id' t).smul_const ((0,v) : Point n Y)).const_add w
  rw [one_smul] at hh
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh).congr_deriv (L.forced_eq bg _ hg hF.differentiableAt)

variable {β : Type} {m : Filter β} {r : β → ℝ} {q : β → Point n Y} {y : Y} {c : ℂ} {F : Point n Y → ℂ}

def trialSweep (q : β → Point n Y) (p : β × ℂ) := L.trialPoint bg v (q p.1) p.2

theorem trial_stable (hq : Tendsto (L.trialSweep bg v q) (discs m r) (L.interiorFilter bg y))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (ha : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ F w)
    (hc : c ≠ 0) (hd : Tendsto (L.forced bg (0,v) F) (L.interiorFilter bg y) (𝓝 c)) :
    ∀ᶠ x in m,Implicit.Trial (L.trialField bg v F (q x)) (discs.correction c) (1/2) (closedBall 0 (r x)) := by
  have ht : ∀ᶠ w in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) w := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  refine discs.trial hc ?_ (hd.comp hq)
  filter_upwards [hq.eventually ha,((L.interiorFilter_snd bg y).comp hq).eventually ht] with p ha ht
  exact L.trial_deriv bg v ht ha

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
include h

theorem Linked.pivot_trial (hs : D.M.TestTerm bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u) :
    ∃ c : ℝ,c ≠ 0 ∧ ∀ {β : Type} {m : Filter β} {r : β → ℝ} {q : β → Point D.n (ComplexSpace B.Y)},
    Tendsto (D.M.trialSweep bg (incline B.Y A.dir) q) (discs m r) (D.M.interiorFilter bg (incline B.Y B.b)) →
    ∀ᶠ x in m,Implicit.Trial (D.M.trialField bg (incline B.Y A.dir) F (q x))
      (discs.correction c) (1/2) (closedBall 0 (r x)) := by
  obtain ⟨_,c,hc,hd⟩ := h.pivot_limit hs he hr
  exact ⟨c,hc,fun hq => D.M.trial_stable _ _ hq h.analytic hs.signed.analytic (Complex.ofReal_ne_zero.mpr hc) hd⟩

end Hilbert16.Insertion.StateGraph


