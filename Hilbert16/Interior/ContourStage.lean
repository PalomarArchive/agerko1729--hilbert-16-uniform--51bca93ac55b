module

public import Hilbert16.Interior.ContourRun
public import Hilbert16.Interior.ContourKernel

@[expose] public section

/-! # Factoring a damped or undamped segment through an analytic residual -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Transfer.ODE
abbrev Trial (X : Type) := X × ℂ

structure Stage (X P A : Type) where
  parameter : Trial X → P
  active : Trial X → A
  factor : Trial X → ℂ
  damp : X → ℂ

namespace Stage
variable {X P A : Type}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup A] [NormedSpace ℂ A] (D : Stage X P A)
  (f : Phase P A → ℂ) {y : P} (K : Kernel f y)

def force (w : State (Trial X)) :=
  let t := (w.1.1,w.2.1)
  D.factor t * residue f (D.parameter t) (D.active t) w.2.2

def value (R : ℝ) := finish (D.force f) (D.damp ∘ Prod.fst) Prod.snd R

structure Fits (y : P) (R B : ℝ) (x : X) : Prop where
  decay : AnalyticAt ℂ D.damp x
  positive : 0 ≤ (D.damp x).re
  parameter : ∀ t : Time,AnalyticAt ℂ D.parameter (x,Transfer.ODE.clock t) ∧ dist (D.parameter (x,Transfer.ODE.clock t)) y ≤ R
  active : ∀ t : Time,AnalyticAt ℂ D.active (x,Transfer.ODE.clock t) ∧ ‖D.active (x,Transfer.ODE.clock t)‖ ≤ R
  factor : ∀ t : Time,AnalyticAt ℂ D.factor (x,Transfer.ODE.clock t)
  cost : Cost (fun t => ‖D.factor (x,t)‖*‖D.active (x,t)‖) B

variable {D f} {x : X} {B : ℝ} {z : ℂ}

theorem Fits.control (h : D.Fits y K.r B x) (hb : K.M*B ≤ 1/2) (hz : ‖z‖+K.M*B < K.r) :
    Control (D.force f) (D.damp ∘ Prod.fst) Prod.snd K.r (K.M*B) (x,z) := by
  let m := fun t : ℝ => K.M*(‖D.factor (x,t)‖*‖D.active (x,t)‖)
  have hp := K.pos
  refine ⟨h.decay.comp_of_eq analyticAt_fst rfl,analyticAt_snd,h.positive,hz,hb,m,h.cost.scale K.bound.le,
    fun _ => mul_nonneg K.bound.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)),?_,?_,?_⟩
  · intro t u hu
    let w : State (Trial X) := ((x,z),Transfer.ODE.clock t,u)
    have hs : AnalyticAt ℂ (fun w : State (Trial X) => (w.1.1,w.2.1)) w :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
    have hv : AnalyticAt ℂ (fun w : State (Trial X) => w.2.2) w := analyticAt_snd.comp analyticAt_snd
    have ha := (h.parameter t).1.comp_of_eq hs rfl
    have hc := (h.active t).1.comp_of_eq hs rfl
    have hf := K.hol _ (in_phase (h.parameter t).2 (h.active t).2 hu)
    have hg := K.hol _ (in_phase (h.parameter t).2 (by simpa using hp.le : ‖(0:A)‖ ≤ K.r) hu)
    exact ((h.factor t).comp_of_eq hs rfl).mul ((hf.comp_of_eq (ha.prod (hc.prod hv)) rfl).sub
      (hg.comp_of_eq (ha.prod (analyticAt_const.prod hv)) rfl))
  · intro t u hu
    simp only [force,norm_mul]
    exact (mul_le_mul_of_nonneg_left (K.size _ _ _ (h.parameter t).2 (h.active t).2 hu) (norm_nonneg _)).trans_eq
      (mul_left_comm _ _ _)
  intro t u v hu hv
  simp only [force,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (K.lip _ _ _ _ (h.parameter t).2 (h.active t).2 hu hv) (norm_nonneg _)).trans_eq ?_
  unfold m
  change _ = K.M*(‖D.factor (x,Transfer.ODE.clock t)‖*‖D.active (x,Transfer.ODE.clock t)‖)*‖u-v‖
  ring

theorem transfer [CompleteSpace X] (h : ∀ᶠ w in 𝓝 x,D.Fits y K.r B w) (hb : K.M*B ≤ 1/2) (hz : ‖z‖+K.M*B < K.r) :
    AnalyticAt ℂ (D.value f K.r) (x,z) ∧ ‖D.value f K.r (x,z)‖ ≤ ‖z‖+K.M*B ∧
      ∃ u,Solved (D.force f) (D.damp ∘ Prod.fst) Prod.snd K.r (x,z) u ∧ u 1 = D.value f K.r (x,z) := by
  apply segment_transfer (B:=K.M*B)
  filter_upwards [(continuous_fst.tendsto (x,z)).eventually h,
    ((continuous_snd.norm.add continuous_const).tendsto (x,z)).eventually_lt_const hz] with p hp hq
  exact hp.control K hb hq

end Stage
end Hilbert16.Interior.Contour

