module

public import Hilbert16.Interior.Action
public import Hilbert16.Interior.Passage

@[expose] public section

/-!
# Short and long nonvanishing box rules (B and C)

The physical time coordinate is logarithmic. Pure-time
profiles have either sign of nonzero exponent. On the long
zero-exponent rule the base and difference coefficients are
separate arguments even when one physically determines the
other. The long nonzero-exponent rule has a single endpoint
layer in front of the complete analytic unit.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

abbrev KernelArg (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ

structure Box (Q : Type) (n : ℕ) where
  layers : Profile n
  weighted : Bool
  start : Bool
  lam : ℝ
  pos : 0 < lam
  f : KernelArg Q n → ℝ

namespace Box

variable {Q : Type} {n : ℕ} (B : Box Q n)

def r := if B.weighted then B.lam else 0

theorem nonneg : 0 ≤ B.r := by cases h : B.weighted <;> simp [r,h,B.pos.le]

def drop (v : Tensor Q n) : KernelArg Q n := (v.1,v.2.1,v.2.2.2)

def model (long : Bool) : Model Q n where
  profiles := B.layers
  endAt := B.start
  lam := B.lam
  pos := B.pos
  base v := if B.weighted then (if long then 0 else v.2.2.1*B.f (drop v))
    else if long then B.f (drop (Model.reset v)) else B.f (drop v)
  gain v := if long && B.weighted then B.f (drop v) else 0
  diff v := if long && !B.weighted then B.f (drop v) else 0
  damp _ := 0

abbrev Params (Q : Type) (n : ℕ) := Q × Amplitudes n × ℝ

def X (p : Params Q n) (t : ℝ) (i : Fin n) :=
  p.2.1 i * wave (B.layers.endAt i) (B.layers.r i) t

def gain (p : Params Q n) (t : ℝ) := p.2.2 * wave B.start B.r t

def amplitudes (p : Params Q n) (t : Plane) (i : Fin n) := B.X p (peak (B.layers.endAt i) t) i

def amount (p : Params Q n) (t : Plane) := B.gain p (peak B.start t)

def weights (long : Bool) (L b : ℝ) : Fin 5 → ℝ :=
  ![L,if long && B.weighted then 0 else L*b, if long && B.weighted then b else 0,
    if long && !B.weighted then b else 0,1]

def coeff (long : Bool) (q : Params Q n × Plane) : Args Q n :=
  (q.1.1,B.amplitudes q.1 q.2,B.weights long (q.2.2-q.2.1) (B.amount q.1 q.2))

theorem val_profile (p : Params Q n) (a b s : ℝ) :
    B.layers.val (B.amplitudes p (a,b)) (b-a) s = B.X p (a+(b-a)*s) := by
  funext i
  simp only [Profile.val,amplitudes,X,wave_layer,show a+(b-a) = b by ring,mul_assoc]

theorem val_gain (p : Params Q n) (a b s : ℝ) :
    B.gain p (a+(b-a)*s) = B.amount p (a,b) *
      (if B.weighted then layer B.start B.lam (b-a) s else 1) := by
  cases h : B.weighted
  · simp [gain,amount,r,h,wave_zero]
  simp [gain,amount,r,h,wave_layer,show a+(b-a) = b by ring,mul_assoc]

theorem val_field (p : Params Q n) (long : Bool) (a b s z : ℝ) :
    (B.model long).field (B.coeff long (p,a,b),s,z) =
      (b-a)*B.gain p (a+(b-a)*s)*B.f (p.1,B.X p (a+(b-a)*s),z) := by
  rw [B.val_gain,← B.val_profile]
  cases h : B.weighted <;> cases long <;>
    simp [Model.field,Model.tensor,Model.reset,model,coeff,weights,drop,h,mul_assoc]
  all_goals ring

theorem amplitudes_bound (p : Params Q n) (a b δ : ℝ)
    (ha : ‖B.X p a‖ < δ) (hb : ‖B.X p b‖ < δ) : ‖B.amplitudes p (a,b)‖ < δ := by
  refine (pi_norm_lt_iff ((norm_nonneg _).trans_lt ha)).mpr fun i => ?_
  unfold amplitudes peak
  split
  · exact (norm_le_pi_norm _ i).trans_lt ha
  exact (norm_le_pi_norm _ i).trans_lt hb

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def regular (K : Set Q) (ρ R : ℝ) :=
  AnalyticOnNhd ℝ B.f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)

theorem model_regular {K : Set Q} {ρ R : ℝ} (h : B.regular K ρ R) (long : Bool) :
    (B.model long).Regular K ρ R := by
  have ha : AnalyticOnNhd ℝ (fun v => B.f (drop v)) (working K ρ R) := by
    intro v hv
    have hh := h (drop v) ⟨hv.1,hv.2.1,hv.2.2.2⟩
    exact hh.comp_of_eq (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))) rfl
  have hx (b : Bool) : AnalyticOnNhd ℝ (fun v => if b then B.f (drop v) else 0) (working K ρ R) := by
    cases b
    · exact fun _ _ => analyticAt_const
    exact ha
  refine ⟨fun v hv => ?_,hx _,hx _,fun _ _ => analyticAt_const,fun _ _ => le_rfl⟩
  have he : AnalyticAt ℝ (fun v : Tensor Q n => v.2.2.1) v :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  cases h' : B.weighted
  · cases long
    · simpa [model,h'] using ha v hv
    have hz : AnalyticAt ℝ Model.reset v :=
      analyticAt_fst.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd))
    simpa [model,h',comp_def] using (ha _ (Model.reset_mem hv)).comp hz
  cases long
  · simp only [model,h',Bool.false_eq_true,↓reduceIte]
    exact he.mul (ha v hv)
  simp only [model,h',↓reduceIte]
  exact analyticAt_const

theorem analytic_coeff (long : Bool) (q : Params Q n × Plane) : AnalyticAt ℝ (B.coeff long) q := by
  have hp : AnalyticAt ℝ (fun p : Params Q n × Plane => p.1.2) q := analyticAt_snd.comp analyticAt_fst
  have hA : AnalyticAt ℝ (fun p : Params Q n × Plane => B.amplitudes p.1 p.2) q :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp (analyticAt_fst.comp hp) i).mul
      (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hb : AnalyticAt ℝ (fun p : Params Q n × Plane => B.amount p.1 p.2) q :=
    (analyticAt_snd.comp hp).mul (analytic_wave _ _ ((analytic_peak _ _).comp analyticAt_snd))
  have hL : AnalyticAt ℝ (fun p : Params Q n × Plane => p.2.2-p.2.1) q :=
    (analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_snd)
  refine (analyticAt_fst.comp analyticAt_fst).prod (hA.prod (analyticAt_pi_iff.mpr ?_))
  intro i
  cases h : B.weighted <;> cases long <;> fin_cases i <;>
    simp [weights,h] <;> first | exact hL | exact hb | exact hL.mul hb | exact analyticAt_const

end Box

end
end Hilbert16.Interior
