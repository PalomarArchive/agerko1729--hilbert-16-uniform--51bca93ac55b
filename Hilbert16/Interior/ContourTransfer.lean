module

public import Hilbert16.Interior.ContourOpen
public import Hilbert16.Interior.ContourModel
public import Hilbert16.Interior.ContourJourney

@[expose] public section

/-! # Uniform holomorphic transfers for both additive models -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

section
variable {P : Type} {m n : ℕ} (C : ℝ) (S : Profile m) (E : Profile n) (up : Bool) (β : Amplitudes n)

def G (f : Phase P (Amps n) → ℂ) (r : ℝ) := Journey.mk up (root C E up) f r
def H (f : Phase (P × Amps m) (Amps n) → ℂ) (r : ℝ) := Journey.mk true (annulus C S E β) f r

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {m n : ℕ} {e : Bool} {C b d : ℝ} {p : P}

structure Allowed (e : Bool) (C b d : ℝ) (p : P) (x : Input P n) : Prop where
  data : Admissible e C x.2.2
  low : b < ‖q x.2.2‖
  param : dist x.1 p < d
  active : ‖x.2.1‖ < d

omit [NormedSpace ℂ P] in
theorem Allowed.near {x : Input P n} (h : Allowed e C b d p x) : ∀ᶠ y in 𝓝 x,Allowed e C b d p y := by
  have ht : ContinuousAt (fun y : Input P n => y.2.2) x := continuousAt_snd.snd
  have hs : ContinuousAt (fun y : Input P n => dist y.1 p) x := continuousAt_fst.dist continuousAt_const
  have ha : ContinuousAt (fun y : Input P n => ‖y.2.1‖) x := continuousAt_snd.fst.norm
  filter_upwards [ht.eventually h.data.near,continuousAt_const.eventually_lt ht.fst.norm h.low,
    hs.eventually_lt continuousAt_const h.param,ha.eventually_lt continuousAt_const h.active] with x ht hl hp ha
  exact ⟨ht,hl,hp,ha⟩

def Transfers (D : Journey (Input P n) P (Amps n)) (C b d : ℝ) (p : P) :=
  ∀ (e : Bool) (u : Trial (Input P n)),Allowed e C b d p u.1 → ‖u.2‖ < d → D.Safe u

variable [CompleteSpace P] (E : Profile n)

theorem transferG (up : Bool) {f : Phase P (Amps n) → ℂ} (K : Kernel f p) (C b : ℝ) :
    ∃ d > (0:ℝ), d < K.r ∧ Transfers (G C E up f K.r) C b d p := by
  obtain ⟨d,hd,hp,ha,_,hb,hz⟩ := margin_exists (M:=K.M) K.pos (slowSum E) (widthG E) 0
  refine ⟨d,hd,hp,fun e u h hu => Journey.safe (G C E up f K.r) K rfl hb (by linarith) fun i => ?_⟩
  filter_upwards [h.near] with x hx
  refine fitsG E up i hx.data (hx.param.trans hp).le
    ((mul_le_mul_of_nonneg_right hx.active.le (Real.exp_pos _).le).trans ha.le) ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hx.active.le (abs_nonneg _))

theorem transferH (S : Profile m) (β : Amplitudes n) {f : Phase (P × Amps m) (Amps n) → ℂ} (K : Kernel f (p,0))
    (hm : Margin E β C b) : ∃ d > (0:ℝ), d < K.r ∧ Transfers (H C S E β f K.r) C b d (p,0) := by
  obtain ⟨d,hd,hp,ha,hf,hb,hz⟩ := margin_exists (M:=K.M) K.pos (fastSum E β) (widthG S) (widthH β)
  refine ⟨d,hd,hp,fun e u h hu => Journey.safe (H C S E β f K.r) K rfl hb (by linarith) fun i => ?_⟩
  filter_upwards [h.near] with x hx
  have hv := hx.param
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right] at hv
  refine fitsH E i S β hx.data (hm.increase E β hx.low.le) (hv.1.trans hp).le
    ((mul_le_mul_of_nonneg_right hv.2.le (Real.exp_pos _).le).trans ha.le)
    ((mul_le_mul_of_nonneg_right hx.active.le (Real.exp_pos _).le).trans hf.le) ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hx.active.le (abs_nonneg _))

end Hilbert16.Interior.Contour

