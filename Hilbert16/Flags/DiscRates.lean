module

public import Hilbert16.Flags.ArcDiscs

@[expose] public section

/-! Quantitative estimates on polynomial discs and their
loss of powers at a point of nonzero height. -/

noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags.DiscEstimate
variable {F : ℂ → ℂ} {z : ℂ} {r M K : ℝ}

lemma DiscData.weaken {N : ℕ} (h : DiscData N F z M) (hk : M ≤ K) : DiscData N F z K :=
  ⟨h.smooth,h.value.trans hk,fun j hj => (h.defect j hj).trans hk⟩

theorem derivative_radius (N : ℕ) : ∃ C ≥ (0:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {r M : ℝ},r ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ r → DiscData N F w M) →
    ‖iteratedFDeriv ℝ N F z‖ ≤ C*M/r^N := by
  obtain ⟨D,hD,hh⟩ := disc_derivatives
  let K := 2*(N:ℝ)+1
  have hk : 1 ≤ K := by unfold K; linarith
  have hk' : 0 < K := zero_lt_one.trans_le hk
  refine ⟨(D*K)^N,by positivity,?_⟩
  intro F z r M hr h
  have hq : r/K ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 hk',(div_le_self hr.1.le hk).trans hr.2⟩
  have hu : 2*N*(r/K) ≤ r := by
    rw [← mul_div_assoc,div_le_iff₀ hk',mul_comm r]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.1.le
  have he := hh N hq (fun w hw => h w (hw.trans hu))
  rw [div_div_eq_mul_div,div_pow,div_mul_eq_mul_div] at he
  exact he

theorem derivative_rate (N k q : ℕ) : ∃ C ≥ (0:ℝ),∀ {F : ℂ → ℂ} {z : ℂ} {v : ℝ},|v| ∈ Ioc 0 1 →
    (∀ w,dist w z ≤ |v|^k → DiscData N F w (2*(2*|v|)^(q+k*N))) →
    ‖iteratedFDeriv ℝ N F z‖ ≤ C*|v|^q := by
  obtain ⟨C,hC,hh⟩ := derivative_radius N
  refine ⟨(C*2)*2^(q+k*N),by positivity,?_⟩
  intro F z v hv h
  have hr : |v|^k ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hv.1 _,pow_le_one₀ hv.1.le hv.2⟩
  refine (hh hr h).trans_eq ?_
  rw [div_eq_iff (pow_ne_zero _ hr.1.ne'),mul_pow,pow_add |v|,pow_mul]
  ring

end Hilbert16.Flags.DiscEstimate

namespace Hilbert16.Flags
variable {β : Type} {m : Filter β} {v : β → ℝ}

def depthRadius (v : β → ℝ) (k : ℕ) (x : β) := |v x|^k

lemma depth_decay (hv : Tendsto v m (𝓝 0)) {k : ℕ} (hk : 0 < k) : Tendsto (depthRadius v k) m (𝓝 0) := by
  have h := hv.abs.pow k
  rw [abs_zero,zero_pow hk.ne'] at h;exact h

end Hilbert16.Flags

