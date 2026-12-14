module

public import Hilbert16.Transfer.Slow.Difference

@[expose] public section

/-! A single budget bounds the size of a step and its Lipschitz constant. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

lemma Uniform.inverse {p : P} {U : Phase P → ℂ} {b R : ℝ}
    (h : Uniform p b R U) : Uniform p b (8*R) (invert U) :=
  ⟨fun hs hz => invert_hol (fun _ => h.hol hs (by simpa)),
   fun hs hz => invert_bound (fun _ => h.hol hs (by simpa)) (fun _ => h.bound hs (by simpa))⟩

lemma speed_sub {U V : Phase P → ℂ} {w} (hu : AnalyticAt ℂ U w) (hv : AnalyticAt ℂ V w) :
    speed (U-V) w = speed U w-speed V w := by
  simp [speed,fderiv_sub hu.differentiableAt hv.differentiableAt]

lemma euler_sub {U V : Phase P → ℂ} {w} (hu : AnalyticAt ℂ U w) (hv : AnalyticAt ℂ V w) :
    euler (U-V) w = euler U w-euler V w := by
  simp [euler,ODE.slope,fderiv_sub hu.differentiableAt hv.differentiableAt]
  ring

namespace Law

variable {L : Law P} {p : P} {b : ℝ} {s z : ℂ} {U V : Phase P → ℂ}

def budget (L : Law P) := max (8*(L.radius+L.size)/L.small) (8*(1+L.size)*L.gain)
def ratio (L : Law P) (p : P) (d : ℝ) := ‖L.step p‖*L.budget/d

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma bpos (L : Law P) : 0 < L.budget := by
  have := L.gain_pos
  have := L.mpos
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma ratio_nonneg (L : Law P) (p : P) {d : ℝ} (hd : 0 < d) : 0 ≤ L.ratio p d :=
  div_nonneg (mul_nonneg (norm_nonneg _) L.bpos.le) hd.le

variable {c d D : ℝ} (h : L.Valid p) (hb : b ≤ L.width) (hc : 0 < c) (hd : 0 < d)
  (he : c+d ≤ b) (hu : Normal p b L.small U)
include h hb hc hd he hu

theorem update_bound : Uniform p c (L.ratio p d * L.small) (L.update U) := by
  have hcb : c ≤ b := by linarith
  have hp := hc.trans_le hcb
  have h₁ : d ≤ 1 := by linarith [L.wle]
  have hv := lift_uniform h hb hu.toUniform hp
  have he' : Uniform p c (L.radius/d+L.size) (L.error U) := by
    refine ⟨fun hs hz => error_hol h hb hu.toUniform hp (tube_mono hcb hs) hz,?_⟩
    intro s z hs hz
    have ht := tube_mono hcb hs
    exact (norm_sub_le _ _).trans (add_le_add ((hv.speeds hd he).bound hs hz)
      (h.bound (tube_mono hb ht) (hv.bound ht hz)))
  refine ⟨fun hs hz => update_hol h hb hu hp (tube_mono hcb hs) hz,?_⟩
  intro s z hs hz
  have hk : 8*(L.radius+L.size) ≤ L.budget*L.small := (div_le_iff₀ L.spos).mp (le_max_left _ _)
  have hm : L.size ≤ L.size/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right L.mpos h₁)
  unfold update
  rw [norm_mul]
  calc
    _ ≤ ‖L.step p‖ * (8*(L.radius/d+L.size)) := mul_le_mul_of_nonneg_left (he'.inverse.bound hs hz) (norm_nonneg _)
    _ ≤ ‖L.step p‖ * (8*(L.radius/d+L.size/d)) := by gcongr
    _ = ‖L.step p‖/d * (8*(L.radius+L.size)) := by ring
    _ ≤ ‖L.step p‖/d*(L.budget*L.small) := by gcongr
    _ = _ := by unfold ratio; ring

theorem update_normal (hk : L.ratio p d ≤ 1) : Normal p c L.small (L.update U) :=
  ⟨(update_bound h hb hc hd he hu).widen (mul_le_of_le_one_left L.spos.le hk),
    fun hs => update_slope_zero h hb hu (by linarith) (tube_mono (by linarith) hs)⟩

variable (hv : Normal p b L.small V) (hf : Uniform p b D (U-V))
include hv hf

theorem update_diff : Uniform p c (L.ratio p d * D) (L.update U-L.update V) := by
  have hcb : c ≤ b := by linarith
  have hp := hc.trans_le hcb
  have h₁ : d ≤ 1 := by linarith [L.wle]
  have hu' := lift_uniform h hb hu.toUniform hp
  have hv' := lift_uniform h hb hv.toUniform hp
  have ht' := lift_diff h hb hp hu.toUniform hv.toUniform hf
  have he' : Uniform p c (L.gain*D/d+L.size*(L.gain*D)) (L.error U-L.error V) := by
    refine ⟨fun hs hz => (error_hol h hb hu.toUniform hp (tube_mono hcb hs) hz).sub
      (error_hol h hb hv.toUniform hp (tube_mono hcb hs) hz),?_⟩
    intro s z hs hz
    have ht := tube_mono hcb hs
    have hi := (ht'.speeds hd he).bound hs hz
    rw [speed_sub (hu'.hol ht hz) (hv'.hol ht hz)] at hi
    rw [Pi.sub_apply,error,error,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hi
      ((h.lip (tube_mono hb ht) (hu'.bound ht hz) (hv'.bound ht hz)).trans
      (mul_le_mul_of_nonneg_left (ht'.bound ht hz) L.mpos)))
  refine ⟨fun hs hz => (update_hol h hb hu hp (tube_mono hcb hs) hz).sub
    (update_hol h hb hv hp (tube_mono hcb hs) hz),?_⟩
  intro s z hs hz
  have hk : 8*(1+L.size)*L.gain ≤ L.budget := le_max_right _ _
  have hD := hf.positive hp
  have hm : L.size*(L.gain*D) ≤ L.size*(L.gain*D)/d :=
    (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (mul_nonneg L.mpos (mul_nonneg L.gain_pos.le hD)) h₁)
  have ha (t : Time) : AnalyticAt ℂ (L.error U) ((p,s),z*circle t) :=
    error_hol h hb hu.toUniform hp (tube_mono hcb hs) (by simpa)
  have ha' (t : Time) : AnalyticAt ℂ (L.error V) ((p,s),z*circle t) :=
    error_hol h hb hv.toUniform hp (tube_mono hcb hs) (by simpa)
  rw [Pi.sub_apply,update,update,← mul_sub,invert,invert,← mul_sub,← mean_sub ha ha',← invert,norm_mul]
  calc
    _ ≤ ‖L.step p‖ * (8*(L.gain*D/d+L.size*(L.gain*D))) :=
      mul_le_mul_of_nonneg_left (he'.inverse.bound hs hz) (norm_nonneg _)
    _ ≤ ‖L.step p‖ * (8*(L.gain*D/d+L.size*(L.gain*D)/d)) := by gcongr
    _ = ‖L.step p‖/d*D*(8*(1+L.size)*L.gain) := by ring
    _ ≤ ‖L.step p‖/d*D*L.budget := by gcongr
    _ = _ := by unfold ratio; ring

end Law
end Hilbert16.Transfer.Slow

