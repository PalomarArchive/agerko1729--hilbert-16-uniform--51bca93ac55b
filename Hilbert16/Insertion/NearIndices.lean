module

public import Hilbert16.Insertion.Prescribed

@[expose] public section

/-! Recover late anchor indices from convergence on the free
neighbourhoods. The indices need not preserve order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable (B : Box) {p : ℕ → B.X}

theorem near_indices (hp : Tendsto p atTop B.drift) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ Tendsto (fun i => p i - B.x (σ i)) atTop (𝓝 0) := by
  classical
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S := fun i n : ℕ => ∃ k, n ≤ k ∧ ‖p i - B.x k‖ ≤ r n
  have hs (n) : ∀ᶠ i in atTop, S i n := by
    have hv : ∀ᶠ x in B.drift, ∃ k, n ≤ k ∧ ‖x - B.x k‖ ≤ r n := by
      rw [drift,eventually_map]
      filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n),
        tendsto_snd.eventually (Metric.ball_mem_nhds (0:B.X) (hr n))] with z hz he
      refine ⟨z.1,hz,?_⟩
      rw [translate,add_sub_cancel_left]
      simpa only [dist_zero_right] using (Metric.mem_ball.mp he).le
    exact hp.eventually hv
  let j := fun i => Nat.findGreatest (S i) i
  have hj : Tendsto j atTop atTop := tendsto_atTop.mpr fun n =>
    ((eventually_ge_atTop n).and (hs n)).mono fun _ h => Nat.le_findGreatest h.1 h.2
  let σ := fun i => Classical.epsilon (fun k => j i ≤ k ∧ ‖p i - B.x k‖ ≤ r (j i))
  have hv : ∀ᶠ i in atTop, j i ≤ σ i ∧ ‖p i - B.x (σ i)‖ ≤ r (j i) := by
    filter_upwards [hs 0] with i hi
    exact Classical.epsilon_spec (Nat.findGreatest_spec (Nat.zero_le i) hi)
  exact ⟨σ,tendsto_atTop_mono' _ (hv.mono fun _ h => h.1) hj,
    squeeze_zero_norm' (hv.mono fun _ h => h.2) (ht.comp hj)⟩

end Hilbert16.Elimination.Box

namespace Hilbert16.Insertion.System
variable {α : Type} (D : System α) {q : ℕ → Space D.f} {c : Y D.f}

theorem in_vicinity (hq : Tendsto q atTop (D.box.drift ×ˢ 𝓝 c)) : Nonempty (D.Vicinity q atTop) := by
  obtain ⟨σ,hs,ht⟩ := D.box.near_indices (tendsto_fst.comp hq)
  exact ⟨σ,hs,c,tendsto_snd.comp hq,ht⟩

end Hilbert16.Insertion.System
