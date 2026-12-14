module

public import Hilbert16.Interior.SectorLimit

@[expose] public section

/-! Sectorial inner rows and common outer jets. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.Row
open Gevrey
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {b s κ u : ℝ}
    (H : Row J b s) {e : Bool} {w x : ℂ} {y : Y}

def pitch := 1/(16*H.A)
lemma pitch_pos : 0 < H.pitch := by have := H.large; unfold pitch; positivity
lemma pitch_eq : 4*H.A*H.pitch=1/4 := by
  have ha : H.A ≠ 0 := by linarith [H.large]
  unfold pitch; field_simp; ring

def mread (out e : Bool) (κ offset : ℝ) (w x : ℂ) (y : Y) :=
  if out then Relative.approx (H.pitch*κ) H.column (w⁻¹,1,y) else H.read e (κ-offset) w x y

def cread (out e : Bool) (q : Option ℂ) (y : Y) :=
  if out then H.column 0 (1,y) else q.elim (H.jet 0 0 y) (fun w => H.fn e 0 (w,y))

def err (κ : ℝ) := 18*H.B*Real.exp (-(H.pitch/8)*κ)
lemma err_pos (κ : ℝ) : 0 < H.err κ := by have := H.pos; unfold err; positivity

theorem match_read (out : Bool) (h : Envelope s (κ-u) w x) (hw : w ∈ (half e b).region) (hy : y ∈ J)
    (hx : out = true → x=1 ∧ κ ≤ 4*‖w‖) (hu : u ≤ 1) (hk : 8 ≤ H.pitch*κ) :
    ‖H.mread out e κ u w x y - H.read e (κ-u) w x y‖ ≤ H.err κ := by
  cases out
  · simp [mread,(H.err_pos κ).le]
  obtain ⟨rfl,hk'⟩ := hx rfl
  have hd : Order (4*H.A) H.pitch κ := ⟨H.pitch_pos,by linarith [H.large],H.pitch_eq.le,hk⟩
  have ht : H.pitch ≤ 1/2 := by
    rw [pitch,div_le_iff₀ (by linarith [H.large])]; linarith [H.large]
  have ha : H.A/‖w‖ ≤ 4*H.A/κ := by
    rw [div_le_div_iff₀ (by linarith [hd.size]) hd.size]
    linarith [mul_le_mul_of_nonneg_left hk' (zero_le_one.trans H.large)]
  rw [norm_sub_rev]
  exact H.collect h hw hy hd ha (by linarith [mul_le_mul_of_nonneg_right ht hd.size.le])

theorem mread_hol (out : Bool) (ho : IsOpen J) (hw : w ∈ (half e b).region) (hy : y ∈ J) :
    AnalyticAt ℂ (H.mread out e κ u w x) y := by
  cases out
  · change AnalyticAt ℂ (fun v => H.read e (κ-u) w x v) y
    unfold read truncate Gevrey.sum
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul (analyticAt_const.mul
      ((H.hol e i (w,y) ⟨hw,hy⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl))
  change AnalyticAt ℂ (fun v => Relative.approx (H.pitch*κ) H.column (w⁻¹,1,v)) y
  unfold Relative.approx truncate Gevrey.sum
  apply Finset.analyticAt_fun_sum
  intro i _
  have ha := H.column_hol ho i (1,y) ⟨mem_ball_zero_iff.mpr (by norm_num),hy⟩
  change AnalyticAt ℂ (fun y => _*(H.column i (1,y)*w⁻¹^i)) _
  exact analyticAt_const.mul ((ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).mul analyticAt_const)

end Hilbert16.Transfer.Sector.Row

