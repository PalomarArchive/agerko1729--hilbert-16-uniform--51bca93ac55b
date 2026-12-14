module

public import Hilbert16.Flags.ResponseOverlap
public import Hilbert16.Flags.Freezing.Compensation
public import Hilbert16.Transfer.Side.Border

@[expose] public section

/-! On a turning collar or flank, compensation at the
next scale alone is insufficient. The ratio of directional
cosines covers the case when the cutoff scale is the parent. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

variable {L b} {A B U p : ℝ} [m.NeBot] {T : L.Moving m A B U p}
  {e : Filter (β × ℂ)} (ord : β × ℂ → Y)
  (h : T.Border b e)

include h
theorem borderCost (j : Fin (n+1)) (s : Option (Fin (n+1))) (hd : L.dep j) (hj : b ≤ j)
    (hl : L.child j < b) (hs : ∀ k ∈ s,k < b) (C : ℝ) :
    ∀ᶠ t in e,C*T.re b t ≤ compensated j s (T.point ord t) := by
  rcases hj.eq_or_lt with rfl|hj
  · cases s with
    | none =>
      let K := max C 1
      have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
      filter_upwards [h.narrow (one_div_pos.mpr hK),((T.re_large b 0).eventually_ge_atTop 0).filter_mono h.zone]
        with t ht hv
      change C*T.re b t ≤ ‖T.Z b t‖ * 1
      rw [← T.modulus_eq,mul_one]
      rw [one_div_mul_eq_div,le_div_iff₀ hK,mul_comm] at ht
      exact (mul_le_mul_of_nonneg_right (le_max_left C 1) hv).trans ht
    | some k =>
      filter_upwards [h.turn (hs k rfl) C] with t ht
      change C*T.re b t ≤ ‖T.Z b t‖ * (T.re k t / ‖T.Z k t‖)
      rw [← T.modulus_eq,← T.modulus_eq,T.radial,T.radial,
        mul_div_cancel_left₀ _ (show T.modulus k t ≠ 0 from (Real.exp_pos _).ne'),mul_left_comm]
      exact mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
  filter_upwards [(T.compensation ord b 0 one_pos (max C 0)).filter_mono h.zone] with t ht
  have he := (ht.dominates j s hd hj hl.le (fun k hk => (hs k hk).le)).2
  change max C 0 * (1+T.re b t) ≤ 1 * _ at he
  rw [one_mul] at he
  exact (mul_le_mul (le_max_left C 0) (le_add_of_nonneg_left zero_le_one) ht.nonneg (le_max_right C 0)).trans he

omit h in
lemma scale_slow {e : Filter (β × ℂ)} (he : e ≤ T.points 0 (T.zone b)) (j : Fin (n+1)) (hj : j ≤ b)
    (ht : ∀ᶠ t in e,T.re j t ≤ T.re b t) : Rate e (T.re b) 0 (T.Z j) := by
  intro a ha
  filter_upwards [(T.log_small j 0 (neg_pos.mpr ha)).filter_mono (he.trans (T.zone_le hj 0)),ht] with t ht hs
  rw [← T.modulus_eq,Moving.modulus,Real.exp_le_exp]
  exact ht.trans (mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr ha.le))


end Hilbert16.Flags.Response
