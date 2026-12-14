module

public import Hilbert16.Elimination.Newton

@[expose] public section

/-! The root nearest the origin is intrinsic whenever a
Newton ball about zero contains a root. -/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Flags
variable {E V : Type*} [NormedAddCommGroup E] [Zero V]

def nearestZero (v : E → V) : E :=
  Classical.epsilon (fun x => v x = 0 ∧ ∀ y,v y = 0 → ‖x‖ ≤ ‖y‖)

lemma nearestZero_eq {v : E → V} {x : E} {r : ℝ} (hx : ‖x‖ ≤ r) (hz : v x = 0)
    (hu : ∀ y,‖y‖ ≤ r → v y = 0 → y = x) : nearestZero v = x := by
  have hh : ∃ s,v s = 0 ∧ ∀ y,v y = 0 → ‖s‖ ≤ ‖y‖ := by
    refine ⟨x,hz,fun y hy => ?_⟩
    by_cases he : ‖y‖ ≤ r
    · rw [hu y he hy]
    exact hx.trans (le_of_not_ge he)
  have ht := Classical.epsilon_spec hh
  exact hu _ ((ht.2 x hz).trans hx) ht.1

namespace nearestZero
variable {β : Type*} {m : Filter β} {H : β → ℝ → ℝ} {d : β × ℝ → ℝ} {c : ℝ}

theorem real_solve (hc : c ≠ 0) (ha : ∀ᶠ p in m ×ˢ 𝓝 0,HasDerivAt (H p.1) (d p) p.2)
    (hd : Tendsto d (m ×ˢ 𝓝 0) (𝓝 c)) (hz : Tendsto (fun x => H x 0) m (𝓝 0)) :
    Tendsto (fun x => nearestZero (H x)) m (𝓝 0) ∧
      (∀ᶠ x in m,H x (nearestZero (H x)) = 0) ∧
      ∀ᶠ p in m ×ˢ 𝓝 0,H p.1 p.2 = 0 → p.2 = nearestZero (H p.1) := by
  let A := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hu := ((hd.const_mul c⁻¹).const_sub 1).norm
  rw [inv_mul_cancel₀ hc,sub_self,norm_zero] at hu
  have hu := ha.and (hu.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  obtain ⟨S,hS,T,hT,hu⟩ := mem_prod_iff.mp hu
  obtain ⟨r,hr,hT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  have hN (x) (hx : x ∈ S) : Elimination.Newton (H x) A 0 r := by
    have he (t : ℝ) (ht : t ∈ closedBall 0 r) := hu (show (x,t) ∈ S ×ˢ T from ⟨hx,hT ht⟩)
    refine ⟨hr,fun _ _ h => mul_left_cancel₀ (inv_ne_zero hc) h,fun _ ht => (he _ ht).1.differentiableAt,?_⟩
    intro t ht
    obtain ⟨h₁,h₂⟩ := he _ ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    rw [h₁.hasFDerivAt.fderiv]
    change ‖z - c⁻¹*(z*d (x,t))‖ ≤ _
    rw [show z-c⁻¹*(z*d (x,t)) = (1-c⁻¹*d (x,t))*z by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg z)
  have he : Tendsto (fun x => ‖A (0-H x 0)‖) m (𝓝 0) := by
    simpa only [sub_self,map_zero,norm_zero,comp_apply] using
      (A.continuous.continuousAt.tendsto.comp (hz.const_sub 0)).norm
  have hv : ∀ᶠ x in m,‖nearestZero (H x)‖ ≤ 2*‖A (0-H x 0)‖ ∧ H x (nearestZero (H x)) = 0 ∧
      ∀ t ∈ closedBall 0 r,H x t = 0 → t = nearestZero (H x) := by
    filter_upwards [hS,he.eventually_lt_const (half_pos hr)] with x hx he
    obtain ⟨s,hs,hz,hb⟩ := (hN x hx).solve he
    have hq (t : ℝ) (ht : t ∈ closedBall 0 r) (hu : H x t = 0) :=
      (hN x hx).injOn ht (ball_subset_closedBall hs) (hu.trans hz.symm)
    rw [nearestZero_eq (r := r) (by simpa using (ball_subset_closedBall hs)) hz (fun t ht => hq t (by simpa using ht))]
    exact ⟨by simpa only [dist_zero_right] using hb,hz,hq⟩
  refine ⟨squeeze_zero_norm' (hv.mono fun _ h => h.1) ?_,hv.mono fun _ h => h.2.1,?_⟩
  · simpa only [mul_zero] using he.const_mul 2
  filter_upwards [tendsto_fst.eventually hv,tendsto_snd.eventually (closedBall_mem_nhds _ hr)] with p hv ht
  exact hv.2.2 _ ht

end nearestZero
end Hilbert16.Flags

