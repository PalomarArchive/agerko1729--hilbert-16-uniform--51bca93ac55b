module

public import Hilbert16.Transfer.Slopes.Frozen
public import Hilbert16.Transfer.Residue.Reserve

@[expose] public section

/-! Summing the untruncated slow-charge series uses only
a fraction of the available damping on the main collar. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

def gap (x : Point n Y) := (2*‖P.Q x‖)⁻¹
def radius (x : Point n Y) := ⌊(P.R.ω*‖P.slope x‖)⁻¹⌋₊

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) {edge : Filter (β × ℂ)} (he : T.Border r edge)
include h hs

lemma ceiling : ∀ᶠ x in T.points 0 (T.zone r), let B := P.R.ω*P.radius (T.point ord x)
    1/2 ≤ B*‖T.eval ord P.slope x‖ ∧ B*‖T.eval ord P.slope x‖ ≤ 1 := by
  have ha := ((P.small h).norm.const_mul P.R.ω).eventually_lt_const (by simp : P.R.ω*‖(0:ℂ)‖ < 1/2)
  filter_upwards [ha,P.largeShape h hs,P.slowShape h hs] with x ha hq hw
  let t := P.R.ω*‖T.eval ord P.slope x‖
  have hp : 0 < t := mul_pos P.R.pos (norm_pos_iff.mpr (div_ne_zero hw.ne hq.ne))
  have hi := Nat.floor_le (inv_pos.mpr hp).le
  have hj := Nat.lt_floor_add_one t⁻¹
  have hh := mul_le_mul_of_nonneg_right hi hp.le
  have hv := mul_lt_mul_of_pos_right hj hp
  rw [inv_mul_cancel₀ hp.ne'] at hh hv
  change 1/2 ≤ P.R.ω*⌊t⁻¹⌋₊*‖T.eval ord P.slope x‖ ∧ P.R.ω*⌊t⁻¹⌋₊*‖T.eval ord P.slope x‖ ≤ 1
  rw [mul_comm P.R.ω,mul_assoc]
  change t < _ at ha
  change 1/2 ≤ ⌊t⁻¹⌋₊*t ∧ ⌊t⁻¹⌋₊*t ≤ 1
  exact ⟨by linarith,hh⟩

lemma loss (N : ℕ) : ∀ᶠ x in T.points 0 (T.zone r),
    P.admits.scale N (P.gap (T.point ord x)) ≤ Real.exp (T.eval ord P.Q x).re ∧
    ‖T.eval ord P.Q x‖ ≤ Real.exp (T.eval ord P.Q x).re := by
  obtain ⟨C,hC,h'⟩ := P.admits.polynomial N
  filter_upwards [P.largeShape h hs,(P.domain h hs).cone.eventually_ge_atTop 2,
    (P.diverges h hs).eventually_ge_atTop (2*C)] with x hv hq ht
  let z := T.eval ord P.Q x
  change 2 ≤ z.re/Real.log (2+‖z‖) at hq
  rw [le_div_iff₀ (Real.log_pos (by linarith [norm_nonneg z]))] at hq
  have hp : C*(2+‖z‖) ≤ Real.exp z.re := by
    calc
      _ ≤ Real.exp C * Real.exp (Real.log (2+‖z‖)) := by rw [Real.exp_log (by positivity)]; gcongr; linarith [Real.add_one_le_exp C]
      _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; change _ ≤ z.re at ht; linarith
  exact ⟨(h' _ hv.norm_pos.ne').trans hp,
    (by linarith [le_mul_of_one_le_left (show 0 ≤ 2+‖z‖ by positivity) hC] : ‖z‖ ≤ Real.exp z.re)⟩

include he

theorem reserve (N : ℕ) : ∀ᶠ x in edge,
    P.admits.Reserve N (P.gap (T.point ord x)) (T.eval ord P.slope x) (T.eval ord P.W x) := by
  have hp := F.B.pos
  have hv := he.zone
  filter_upwards [(P.good h).filter_mono hv,P.transverse h hs he,(P.loss h hs N).filter_mono hv,
    (((P.delayed h hs).const_mul_atTop P.R.pos).eventually_ge_atTop 4).filter_mono hv,
    P.turn h hs he (4/F.A) (by positivity),(P.largeShape h hs).filter_mono hv] with x hc ht hl hw hu hq
  have hn := hq.norm_pos
  have hd : 0 < 2*‖P.Q (T.point ord x)‖ := mul_pos two_pos hn
  refine ⟨hc,inv_pos.mpr hd,?_,hw,?_⟩
  · rw [gap,← one_div,div_lt_iff₀ hd]
    change 1 < |(T.eval ord P.slope x).im| * (2*‖T.eval ord P.Q x‖)
    linarith
  have hj := Real.log_le_log (zero_lt_one.trans_le P.admits.scale_one) hl.1
  rw [Real.log_exp] at hj
  unfold Cluster.Family.Small.price
  have he' := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*‖T.eval ord P.slope x‖/F.A by positivity)
  simp only [div_eq_mul_inv] at he' hu ⊢
  linarith only [he',hu]

lemma pays (D : ℝ) : ∀ᶠ x in edge,
    D*(T.eval ord P.Q x).re ≤ ((P.radius (T.point ord x):ℝ)+1)*P.R.ω*(T.eval ord P.W x).re/2 := by
  have hv := he.zone
  filter_upwards [(P.ceiling h hs).filter_mono hv,P.turn h hs he (4*|D|) (by positivity),
    (P.largeShape h hs).filter_mono hv,(P.slowShape h hs).filter_mono hv] with x ht hu hq hw
  let t := P.R.ω*P.radius (T.point ord x)
  have hp : 0 ≤ t := mul_nonneg P.R.pos.le (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hu hp
  have hi := mul_le_mul_of_nonneg_left ht.1 (mul_nonneg (abs_nonneg D) hq.first.le)
  unfold t at hh
  linarith only [hi,hh,mul_nonneg P.R.pos.le hw.first.le,mul_le_mul_of_nonneg_right (le_abs_self D) hq.first.le]

end SmallSlope
end Hilbert16.Flags.Layout
