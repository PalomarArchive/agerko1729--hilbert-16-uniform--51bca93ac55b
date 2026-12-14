module

public import Hilbert16.Flags.ExteriorTaylor
public import Hilbert16.Flags.ExtendGap

@[expose] public section

/-! The exponential gain of the slowest pivot absorbs
each fixed number of divisions on its real-centered discs. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout.TestPath
open DiscEstimate
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {drift : Option ℝ} (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ} {u c : ℝ}

lemma divided_disc (hc : -B ≤ c) (hu : c+1 ≤ u) (hz : z ∈ closedBall (u:ℂ) ((D.logRate i).radius u)) :
    c ≤ z.re ∧ z ∈ D.core i 1 ∧
      DiscEstimate.cost ((D.logRate i).radius u) ≤ (512+penalty)*((D.logRate i).val z.re)^2 := by
  let g := D.logRate i
  have hp : -B ≤ u := by linarith
  have hv : ‖z-(u:ℂ)‖ ≤ g.radius u := by simpa [dist_eq_norm] using hz
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hr
  have hh : c ≤ z.re := by linarith [g.radius_one hp,hr.1]
  have hx := hc.trans hh
  have ht : |z.im| ≤ g.radius u := by simpa using (Complex.abs_im_le_norm _).trans hv
  have he := (mul_le_mul_of_nonneg_right ht (g.speed_pos hx).le).trans (g.local_speed hp hx hr.2)
  exact ⟨hh,D.small_core hx (he.trans_lt (by norm_num)),g.disc_cost hp hx (by linarith [hr.1])⟩

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k : ℕ} {v ε : ℝ} {F G : β × ℂ → ℂ}

def divisionCost (i : Fin (n+1)) (x : β × ℂ) := (512+penalty)*(T.val i x)^2

lemma division_nonneg (i x) : 0 ≤ T.divisionCost i x := by
  unfold divisionCost
  have := penalty_nonneg
  positivity

lemma division_absorbed (i k N) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i), (T.divisionCost i x)^N * Real.exp (-v*T.re i x) ≤ ε := by
  have hw := (T.re_large i k).eventually (Defects.poly_exp (((512+penalty)*4)^N/ε) (2*N) hv)
  filter_upwards [hw,T.re_exp i k,(T.val_large i k _).eventually_ge_atTop 0] with x hw hr hval
  have ht : T.val i x ≤ 2*T.re i x := by linarith [Real.add_one_le_exp (T.val i x/2)]
  have hpow := pow_le_pow_left₀ hval ht 2
  have ha : T.divisionCost i x ≤ ((512+penalty)*4)*(T.re i x)^2 := by
    unfold divisionCost
    exact (mul_le_mul_of_nonneg_left hpow (by linarith [penalty_nonneg])).trans_eq (by ring)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  refine (pow_le_pow_left₀ (T.division_nonneg _ _) ha N).trans ?_
  rw [mul_pow,← pow_mul,mul_comm ε]
  rwa [div_mul_eq_mul_div,div_le_iff₀ he] at hw

variable {T} [m.NeBot]

lemma CenterExtension.damping (h : T.CenterExtension i k v 0 G F) (hv : 0 < v) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.core 0 1),ContDiffAt ℝ 1 (sectionAt x.1 F) x.2 ∧
      (T.divisionCost 0 x)^N * ‖F x‖ ≤ ε ∧
      (T.divisionCost 0 x)^N * ‖delta F x‖ ≤ ε*|x.2.im|^N := by
  have hp := T.core_zone 0 k ⟨one_pos,le_rfl⟩
  have hu := (h.defect.damped h.smooth.costs N hv.le).filter_mono hp
  have ht := h.limit.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  filter_upwards [ht,hu,(T.division_absorbed 0 k N hv he).filter_mono hp,h.smooth.smooth.filter_mono hp]
    with x ht hu he hs
  have hb := pow_nonneg (T.division_nonneg 0 x) N
  have hf : ‖F x‖ ≤ Real.exp (-v*T.re 0 x) := by
    rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using ht
  refine ⟨hs,(mul_le_mul_of_nonneg_left hf hb).trans he,(mul_le_mul_of_nonneg_left hu hb).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)
end Hilbert16.Flags.Layout.Moving
