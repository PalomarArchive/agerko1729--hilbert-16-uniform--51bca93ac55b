module

public import Hilbert16.Interior.Kit

@[expose] public section

/-!
# Simple-root transfers in the damped direction (D and E)

In D the arguments L and W are independent, and the
normalized field does not contain W/L. In E the arguments
are L and the peak gain. Real solvability holds without
an upper bound on either gain. Additional restrictions for
asymptotic estimates can be imposed on this real domain.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

structure Damped (Q : Type) (n : ℕ) extends Box Q n where
  unit : Q × Amplitudes n → ℝ

namespace Damped

variable {Q : Type} {n : ℕ} (D : Damped Q n)

abbrev Independent (Q : Type) (n : ℕ) := Q × Amplitudes n × Plane

def encode (w : Independent Q n) : Args Q n :=
  let L := w.2.2.1
  let W := w.2.2.2
  (w.1,w.2.1,![L,0,0,1,if D.weighted then L*W else W])

def model : Model Q n where
  profiles := D.layers
  endAt := D.start
  lam := D.lam
  pos := D.pos
  base _ := 0
  gain _ := 0
  diff v := D.f (Box.drop v)
  damp v := if D.weighted then v.2.2.1 * D.unit (v.1,v.2.1) else 1

def F (u : Independent Q n × Plane) := D.model.field (D.encode u.1,u.2)

def coeff (w : Box.Params Q n × Plane) : Independent Q n :=
  let L := w.2.2-w.2.1
  let b := D.toBox.amount w.1 w.2
  (w.1.1,D.toBox.amplitudes w.1 w.2,L,if D.weighted then b else L*b)

def velocity (p : Box.Params Q n) (t z : ℝ) :=
  let a := D.toBox.X p t
  let k := if D.weighted then D.unit (p.1,a) else 1
  D.f (p.1,a,z) - D.f (p.1,0,z) - D.toBox.gain p t*k*z

theorem val_field (p : Box.Params Q n) (a b s z : ℝ) :
    D.F (D.coeff (p,a,b),s,z) = (b-a)*D.velocity p (a+(b-a)*s) z := by
  unfold velocity
  rw [D.toBox.val_gain,← D.toBox.val_profile]
  cases h : D.weighted <;>
    simp [F,model,Model.field,Model.tensor,Model.reset,encode,coeff,Box.drop,h] <;> ring

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def Regular (K : Set Q) (ρ R : ℝ) : Prop :=
  D.toBox.regular K ρ R ∧ AnalyticOnNhd ℝ D.unit (K ×ˢ Metric.closedBall 0 ρ) ∧
    ∀ u ∈ K ×ˢ Metric.closedBall 0 ρ, 0 ≤ D.unit u

theorem regular {K : Set Q} {ρ R : ℝ} (h : D.Regular K ρ R) : D.model.Regular K ρ R := by
  have ha : AnalyticOnNhd ℝ (fun v => D.f (Box.drop v)) (working K ρ R) := by
    intro v hv
    have hh := h.1 (Box.drop v) ⟨hv.1,hv.2.1,hv.2.2.2⟩
    exact hh.comp_of_eq (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))) rfl
  refine ⟨fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,ha,?_,?_⟩
  · intro v hv
    have he : AnalyticAt ℝ (fun v : Tensor Q n => v.2.2.1) v :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hu := h.2.1 (v.1,v.2.1) ⟨hv.1,hv.2.1⟩
    cases hx : D.weighted
    · simp only [model,hx,Bool.false_eq_true,↓reduceIte]
      exact analyticAt_const
    simp only [model,hx,↓reduceIte]
    exact he.mul (hu.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl)
  intro v hv
  simp only [model]
  split
  · exact mul_nonneg hv.2.2.1.1 (h.2.2 _ ⟨hv.1,hv.2.1⟩)
  exact zero_le_one

theorem analytic_encode (q : Independent Q n) : AnalyticAt ℝ D.encode q := by
  have hL : AnalyticAt ℝ (fun u : Independent Q n => u.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hW : AnalyticAt ℝ (fun u : Independent Q n => u.2.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  refine analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod (analyticAt_pi_iff.mpr ?_))
  intro i
  cases D.weighted <;> fin_cases i <;> simp <;>
    first | exact analyticAt_const | exact hL | exact hW | exact hL.mul hW

theorem analytic_coeff (q : Box.Params Q n × Plane) : AnalyticAt ℝ D.coeff q := by
  have ha := D.toBox.analytic_coeff false q
  have hA : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => D.toBox.amplitudes p.1 p.2) q :=
    analyticAt_fst.comp (analyticAt_snd.comp ha)
  have hp : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => p.1.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hb : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => D.toBox.amount p.1 p.2) q :=
    hp.mul (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hL : AnalyticAt ℝ (fun p : Box.Params Q n × Plane => p.2.2-p.2.1) q :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  refine (analyticAt_fst.comp analyticAt_fst).prod (hA.prod (hL.prod ?_))
  cases D.weighted <;> simp
  · exact hL.mul hb
  exact hb

theorem analytic_at {w : Independent Q n} {u : Plane}
    (h : AnalyticAt ℝ D.model.field (D.encode w,u)) : AnalyticAt ℝ D.F (w,u) :=
  h.comp_of_eq (((D.analytic_encode w).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl

theorem encoded_valid {w : Independent Q n} {u : ℝ} (h : (D.encode w,u) ∈ valid D.model.field) :
    (w,u) ∈ valid D.F := by
  obtain ⟨z,hz,hs⟩ := h
  exact ⟨z,hz,fun t ht => ⟨(hs _ ht).1,D.analytic_at (hs _ ht).2⟩⟩

end Damped
end
end Hilbert16.Interior
