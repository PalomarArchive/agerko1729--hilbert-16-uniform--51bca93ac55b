module

public import Hilbert16.Transfer.Slopes.Holo

@[expose] public section

/-! Every slow-charge cutoff in a fixed relative interval
about the inverse slope gives arbitrary exponential accuracy
on the leading transition collars. -/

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

open Cluster
def cut (H B : ℝ) := P.R.cut F.B.pos H B
def truncate (H B : ℝ) := F.keep (P.cut H B) ∘ P.coords

lemma polynomial (N : ℕ) : ∃ C ≥ (0:ℝ), ∀ z : ℂ, ‖z‖ ≠ 0 →
    (P.R.cost F.B.pos N ‖z‖⁻¹).constant*(∑' w,F.B.weightOf w) ≤ C*(2+‖z‖)^(N+1) := by
  let K := 1+2*((N:ℝ)+1)/P.R.ω
  have hp := P.R.pos
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hW : 0 ≤ ∑' w,F.B.weightOf w := tsum_nonneg F.B.wpos
  refine ⟨K^(N+1)*(∑' w,F.B.weightOf w),by positivity,fun z hz => ?_⟩
  have ht : (P.R.cost F.B.pos N ‖z‖⁻¹).bonus ≤ K*(2+‖z‖) := by
    apply max_le
    · linarith [mul_nonneg (zero_le_one.trans hK) (norm_nonneg z)]
    rw [show 2*((N:ℝ)+1)/(P.R.ω*‖z‖⁻¹) = (K-1)*‖z‖ by unfold K; field_simp; ring]
    linarith [norm_nonneg z]
  have hv := pow_le_pow_left₀ (zero_le_one.trans (P.R.cost F.B.pos N ‖z‖⁻¹).large) ht (N+1)
  rw [mul_pow] at hv
  exact (mul_le_mul_of_nonneg_right hv hW).trans_eq (mul_right_comm _ _ _)

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) {H t : ℝ} {edge : Filter (β × ℂ)} (he : T.Border r edge)
include h hs he

theorem frozen (hH : 0 < H) (ht : 0 < t) : ∃ C, ∀ᶠ x in edge,
    ∀ B : ℝ, t ≤ B*‖T.eval ord P.slope x‖ → B*‖T.eval ord P.slope x‖ ≤ 1 →
      ‖T.eval ord P.value x-T.eval ord (P.truncate H B) x‖ ≤ Real.exp (C-(H*P.ρ/16)*T.re r x) := by
  have hp := F.B.pos
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(2*H+1)/F.A)
  rw [div_lt_iff₀ hp] at hN
  have hn : 2*H+1 ≤ F.A*(N+1)/2 := by linarith
  obtain ⟨C,hC,hc⟩ := P.polynomial N
  refine ⟨C,?_⟩
  have hv := he.zone
  have ho := (h.band.higher (Fin.zero_le r)).mem.filter_mono hv
  have hg := (P.domain h hs).cone.eventually_ge_atTop (8*((N:ℝ)+1)/H)
  filter_upwards [ho,(P.lower h hs).filter_mono hv,(P.region h hs).filter_mono hv,P.transverse h hs he,
    P.turn h hs he (H/(2*t)) (by positivity), (P.ratio_mul h hs).filter_mono hv,hg.filter_mono hv]
      with x hy hq hz hi hu hw hg B hB hb
  let c := T.eval ord P.slope x
  let z := T.eval ord P.Q x
  change 1 ≤ |c.im| * ‖z‖ at hi
  have h₀ : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hi) (abs_nonneg _)
  have hd : ‖z‖⁻¹ ≤ |c.im| := by rw [← one_div,div_le_iff₀ h₀]; exact hi
  have hbp : 0 ≤ B := (pos_of_mul_pos_left (ht.trans_le hB) (norm_nonneg _)).le
  have he' : H*z.re/2 ≤ B*(c*z).re := by
    rw [← hw] at hu
    change H/(2*t)*z.re*‖c‖ ≤ (c*z).re at hu
    change t ≤ B*‖c‖ at hB
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_left hu hbp,mul_le_mul_of_nonneg_left hB (mul_pos hH hz.first).le]
  have hf := P.admits.estimate hz (h.subset hy) (inv_pos.mpr h₀) hd hn hb he'
  have hh : ((N:ℝ)+1)*Real.log (2+‖z‖) ≤ H*z.re/8 := by
    change 8*((N:ℝ)+1)/H ≤ z.re/Real.log (2+‖z‖) at hg
    rw [div_le_div_iff₀ hH (Real.log_pos (by linarith [h₀]))] at hg
    linarith
  refine hf.trans ((mul_le_mul_of_nonneg_right (hc z h₀.ne') (Real.exp_pos _).le).trans ?_)
  change C*(2+‖z‖)^(N+1)*Real.exp (-H*z.re/4) ≤ _
  have h' := Real.add_one_le_exp C
  calc
    _ ≤ Real.exp C*(2+‖z‖)^(N+1)*Real.exp (-H*z.re/4) := by gcongr; linarith
    _ ≤ _ := by
      rw [← Real.exp_log (show 0 < 2+‖z‖ by positivity),← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
        Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
      change _ ≤ z.re at hq
      linarith only [hh,mul_le_mul_of_nonneg_left hq hH.le]

end SmallSlope
end Hilbert16.Flags.Layout
