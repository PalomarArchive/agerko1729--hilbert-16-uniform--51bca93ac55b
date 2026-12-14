module

public import Hilbert16.Transfer.Slow.Taylor

@[expose] public section

/-! A bounded family on discs shrinking like the reciprocal of the order.
Successive differences vanish to increasing order in the last variable. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure Family (J : Set Y) where
  read : ℕ → (Y × ℂ) × ℂ → ℂ
  C : ℝ
  M : ℝ
  pos : 0 < C
  nonneg : 0 ≤ M
  hol : ∀ (j : ℕ) y, y ∈ J → ∀ z w, ‖z‖ ≤ 1 → C*((j:ℝ)+1)*‖w‖ ≤ 1 → AnalyticAt ℂ (read j) ((y,z),w)
  bound : ∀ (j : ℕ) y, y ∈ J → ∀ z w, ‖z‖ ≤ 1 → C*((j:ℝ)+1)*‖w‖ ≤ 1 → ‖read j ((y,z),w)‖ ≤ M
  decay : ∀ (j : ℕ) y, y ∈ J → ∀ z, ‖z‖ ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ w in 𝓝 (0:ℂ), ‖read (j+1) ((y,z),w)-read j ((y,z),w)‖ ≤ B*‖w‖^(j+1)

namespace Family

variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}

def scale (j : ℕ) := F.C*((j:ℝ)+1)
lemma scale_pos (j : ℕ) : 0 < F.scale j := mul_pos F.pos (by positivity)

def layer (k : ℕ) (p : Y × ℂ) := Taylor.term (fun w => F.read k (p,w)) k
def coeff (v k : ℕ) (y : Y) := Taylor.term (fun z => F.layer k (y,z)) v

lemma layer_hol (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (k : ℕ) : AnalyticAt ℂ (F.layer k) (y,z) :=
  Taylor.hol (F.hol k y hy z 0 hz (by simp)) k

lemma coeff_hol (hy : y ∈ J) (v k : ℕ) : AnalyticAt ℂ (F.coeff v k) y :=
  Taylor.hol (F.layer_hol hy (by norm_num) k) v

lemma disc (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    Taylor.Disc (fun w => F.read j ((y,z),w)) (F.scale j)⁻¹ F.M := by
  have hi {w : ℂ} (hw : ‖w‖ ≤ (F.scale j)⁻¹) : F.scale j*‖w‖ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hw (F.scale_pos j).le).trans_eq (mul_inv_cancel₀ (F.scale_pos _).ne')
  refine ⟨inv_pos.mpr (F.scale_pos j),fun w hw => ?_,fun w hw => F.bound j y hy z w hz (hi hw)⟩
  exact (F.hol j y hy z w hz (hi hw)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma adjacent (hy : y ∈ J) (hz : ‖z‖ ≤ 1) {j k : ℕ} (hk : k ≤ j) :
    Taylor.term (fun w => F.read (j+1) ((y,z),w)) k = Taylor.term (fun w => F.read j ((y,z),w)) k := by
  let f := fun i w => F.read i ((y,z),w)
  have ha (i : ℕ) : AnalyticAt ℂ (f i) 0 :=
    (F.disc hy hz i).hol _ (by simpa using (F.disc hy hz i).pos.le)
  obtain ⟨B,hB,he⟩ := F.decay j y hy z hz
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp ((ha (j+1)).sub (ha j) |>.eventually_analyticAt.and he)
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ), Taylor.Disc (f (j+1)-f j) d (B*d^(j+1)) := by
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hp
    have he' {w : ℂ} (hw : ‖w‖ ≤ d) := h (y := w) (by simpa using hw.trans_lt hd)
    exact ⟨hp,fun w hw => (he' hw).1,fun w hw => (he' hw).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) hB)⟩
  have he' := Taylor.coefficient_zero (Nat.lt_succ_of_le hk) hv
  rw [Taylor.term_sub (ha _) (ha _),sub_eq_zero] at he'
  exact he'

theorem fixed (hy : y ∈ J) (hz : ‖z‖ ≤ 1) {j k : ℕ} (hk : k ≤ j) :
    Taylor.term (fun w => F.read j ((y,z),w)) k = F.layer k (y,z) := by
  induction j,hk using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (F.adjacent hy hz hj).trans ih

lemma phase (hy : y ∈ J) {k j : ℕ} (hk : k ≤ j) :
    Taylor.Disc (fun z => F.layer k (y,z)) 1 (F.M*(F.scale j)^k) := by
  refine ⟨by norm_num,fun z hz => (F.layer_hol hy hz k).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  intro z hz
  simpa [F.fixed hy hz hk,inv_pow] using (F.disc hy hz j).coefficient k

end Family
end Hilbert16.Transfer.Slow

