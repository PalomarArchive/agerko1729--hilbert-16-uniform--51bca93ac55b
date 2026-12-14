module

public import Hilbert16.Interior.ContourSlow
public import Hilbert16.Interior.ContourFast

@[expose] public section

/-! # Simultaneous complex estimates for the lists of slow and fast profiles -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

abbrev Amps (n : ℕ) := Fin n → ℂ
variable {n : ℕ} (E : Profile n) (up : Bool) (β : Amplitudes n)

def slow (v : Site) (a : Amps n) (z : ℂ) (i : Fin n) :=
  a i * power v (Links.Action.inner up (E.endAt i)) (Links.Action.weights E up i) z

def fast (v : Site) (p : Segment) (a : Amps n) (t : ℂ) (i : Fin n) :=
  a i * layer v p (E.endAt i) (4*E.r i) (β i) t

def slowSum := ∑ i,slowPrice (E.r i)
def fastSum := ∑ i,fastPrice (4*E.r i) (β i)

def widthG := Real.exp (3*‖E.r‖)
def widthH := Real.exp ‖β‖

structure Margin (C b : ℝ) : Prop where
  price : ∀ i,1+2*|β i| ≤ (4*E.r i)*C
  rate : ∀ i,12*|β i| ≤ (4*E.r i)*b

theorem Margin.increase {C b d : ℝ} (h : Margin E β C b) (hb : b ≤ d) : Margin E β C d :=
  ⟨h.price,fun i => (h.rate i).trans (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (E.positive i).le))⟩

theorem margin : ∃ C > (0:ℝ), ∃ b > (1:ℝ), Margin E β C b := by
  obtain ⟨c,hc,h⟩ := Additive.threshold (Links.Action.four E) (fun i => 1+12*|β i|)
  have h₁ i : 1+12*|β i| ≤ (4*E.r i)*c := by
    exact ((le_abs_self _).trans (h i)).trans_eq (mul_comm _ _)
  refine ⟨c,hc,c+1,by linarith,Margin.increase E β (b:=c) ?_ (lt_add_one _).le⟩
  exact ⟨fun i => by linarith [h₁ i,abs_nonneg (β i)],fun i => by linarith [h₁ i]⟩

theorem Cost.array {k : ℝ → ℂ} {a : Amps n} {u : ℝ → Amps n} {m : Fin n → ℝ}
    (h : ∀ i,Cost (fun t => ‖k t‖*‖u t i‖) (m i)) :
    Cost (fun t => ‖k t‖*‖a*u t‖) (‖a‖*∑ i,m i) := by
  classical
  refine ((Cost.sum Finset.univ fun i _ => h i).scale (norm_nonneg a)).mono le_rfl fun t _ => ?_
  have hv : ‖u t‖ ≤ ∑ i,‖u t i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [Finset.sum_apply,← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le a (u t)).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _)

variable {e : Bool} {C : ℝ} {v : Site} {p : Segment} {t : ℝ} (a : Amps n)

theorem Route.slow (h : Route e v p) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Contour.slow E up v a (clock v p t)‖ ≤ ‖a‖*widthG E := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr fun i => ?_
  let b := Links.Action.inner up (E.endAt i)
  have hp := (h.slow_bound ht b (E.positive i).le).trans (mul_le_of_le_one_right (Real.exp_pos _).le
    (h.model_bound ht b (E.positive i).le))
  have hk : Real.exp (3*E.r i) ≤ widthG E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (norm_le_pi_norm E.r i)) (by norm_num))
  rw [Contour.slow,norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (hp.trans hk) (norm_nonneg _) (norm_nonneg _)

theorem Route.slowSum (h : Route e v p) :
    Cost (fun t => ‖chargeG v p t‖*‖Contour.slow E up v a (clock v p t)‖) (‖a‖*Contour.slowSum E) :=
  Cost.array (u := fun t i => power v (Links.Action.inner up (E.endAt i)) (Links.Action.weights E up i) (clock v p t))
    (fun i => h.slow_cost _ (E.positive i))

theorem Admissible.fast (h : Admissible e C v) (m : Margin E β C ‖q v‖) (j : Leg) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Contour.fast E β v (piece C v j) a t‖ ≤ ‖a‖*widthH β := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr fun i => ?_
  have hp := h.layer_bound (E.endAt i) j ((Links.Action.four E).positive i) (m.price i) (m.rate i) ht
  rw [Contour.fast,norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (hp.trans (Real.exp_le_exp.mpr (norm_le_pi_norm β i))) (norm_nonneg _) (norm_nonneg _)

theorem Admissible.fastSum (h : Admissible e C v) (m : Margin E β C ‖q v‖) (j : Leg) :
    Cost (fun t => ‖chargeH v (piece C v j) t‖*‖Contour.fast E β v (piece C v j) a t‖) (‖a‖*Contour.fastSum E β) :=
  Cost.array (u := fun t i => layer v (piece C v j) (E.endAt i) (4*E.r i) (β i) t)
    (fun i => h.fast_cost _ j ((Links.Action.four E).positive i) (m.price i) (m.rate i))

end Hilbert16.Interior.Contour

