module

public import Hilbert16.Transfer.Slow.Budget

@[expose] public section

/-! Geometric decrease of successive differences on shrinking tubes.
For order J the final tube has half the initial width. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

def series (L : Law P) : ℕ → Phase P → ℂ
  | 0 => 0
  | j+1 => L.update (L.series j)

def profile (L : Law P) (j : ℕ) := L.lift (L.series j)

def cost (L : Law P) := 2*L.budget/L.width

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma cost_pos (L : Law P) : 0 < L.cost := div_pos (mul_pos (by norm_num) L.bpos) L.wpos

lemma zero_normal : Normal p b L.small (0 : Phase P → ℂ) := by
  refine ⟨⟨fun _ _ => analyticAt_const, fun _ _ => ?_⟩,fun _ => ?_⟩
  · simpa using L.spos.le
  simp [ODE.slope]

variable (h : L.Valid p) {d : ℝ}
include h

theorem series_normal (hd : 0 < d) (hr : L.ratio p d ≤ 1) (j : ℕ)
    (hb : 0 < b) (he : b+(j:ℝ)*d ≤ L.width) : Normal p b L.small (L.series j) := by
  induction j generalizing b with
  | zero => exact zero_normal
  | succ j ih =>
    have he' : (b+d)+(j:ℝ)*d ≤ L.width := by push_cast at he; linarith
    have hu := ih (add_pos hb hd) he'
    exact update_normal h ((le_add_of_nonneg_right (by positivity)).trans he') hb hd le_rfl hu hr

theorem series_diff (hd : 0 < d) (hr : L.ratio p d ≤ 1) (j : ℕ)
    (hb : 0 < b) (he : b+((j:ℝ)+1)*d ≤ L.width) :
    Uniform p b (L.ratio p d^(j+1)*L.small) (L.series (j+1)-L.series j) := by
  induction j generalizing b with
  | zero =>
    have he' : b+d ≤ L.width := by simpa using he
    simpa [series] using update_bound h he' hb hd le_rfl (zero_normal (p := p) (L := L))
  | succ j ih =>
    have he' : (b+d)+((j:ℝ)+1)*d ≤ L.width := by push_cast at he; linarith
    have hm := add_pos hb hd
    have hu := series_normal h hd hr (j+1) hm (by simpa using he')
    have hv := series_normal h hd hr j hm (by linarith)
    have hw := update_diff h ((le_add_of_nonneg_right (by positivity)).trans he') hb hd le_rfl hu hv (ih hm he')
    rw [← mul_assoc,← pow_succ'] at hw
    exact hw

def scale (L : Law P) (j : ℕ) (p : P) := L.cost*((j:ℝ)+1)*‖L.step p‖

structure Order (L : Law P) (p : P) (j : ℕ) : Prop where
  first : Normal p (L.width/2) L.small (L.series j)
  next : Normal p (L.width/2) L.small (L.series (j+1))
  decay : Uniform p (L.width/2) (L.scale j p^(j+1)*L.small) (L.series (j+1)-L.series j)

theorem order (j : ℕ) (he : L.scale j p ≤ 1) : L.Order p j := by
  let d := L.width/(2*((j:ℝ)+1))
  have h₀ := L.wpos
  have hb := half_pos h₀
  have hd : 0 < d := by unfold d; positivity
  have heq : L.ratio p d = L.scale j p := by unfold ratio scale cost d; field_simp
  have hr := heq.le.trans he
  have hw : L.width/2+((j:ℝ)+1)*d ≤ L.width := by
    apply le_of_eq
    unfold d
    field_simp
    ring
  refine ⟨series_normal h hd hr j hb (by linarith),series_normal h hd hr (j+1) hb (by simpa using hw),?_⟩
  rw [← heq]
  exact series_diff h hd hr j hb hw

lemma profile_bound (j) (he : L.scale j p ≤ 1) : Uniform p (L.width/2) L.radius (L.profile j) :=
  lift_uniform h (half_le_self L.wpos.le) (order h j he).first.toUniform (half_pos L.wpos)

lemma profile_diff (j) (he : L.scale j p ≤ 1) :
    Uniform p (L.width/2) (L.gain*(L.scale j p^(j+1)*L.small)) (L.profile (j+1)-L.profile j) := by
  have h' := order h j he
  exact lift_diff h (half_le_self L.wpos.le) (half_pos L.wpos) h'.next.toUniform h'.first.toUniform h'.decay

end Law
end Hilbert16.Transfer.Slow

