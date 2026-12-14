module

public import Hilbert16.Transfer.Slopes.Imaginary

@[expose] public section

/-! A released generator with positive leading coefficient
has phase error small even relative to a slower angular speed. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer.Cluster

variable [m.NeBot] {t : Fin (n+1)}

lemma phase_exp (c : Fin (n+1) → ℝ) (hA : 0 < A) (hc : Head c j) (hb : Buffers A c)
    (hj : j ≤ i) (hi : i < Fin.last n) {C : ℝ}
    (hg : ∀ᶠ x in T.points 0 (T.zone j), ‖G x‖ ≤ C)
    (hv : ∀ᶠ x in T.points 0 (T.zone j), |(G x).im| ≤ T.breadth t x) :
    PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t)
      (fun x => Complex.exp (-(T.layer c Finset.univ x + G x))) 0 := by
  have ha := (T.annulus_zone i 0).trans (T.zone_le hj 0)
  have hs := (T.layer_large c hA hc hb hg).mono_left ha
  refine PhaseLimit.of_bound ?_ (T.breadth_pos hi 0 t) fun ε he => ?_
  · rw [Complex.ofReal_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp,Complex.neg_re]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
  let d := (c j - (∑ k ∈ Finset.Iio j, |c k|)/A)/4
  have hp : 0 < d := by unfold d; linarith [hb j hc]
  let L' := ∑ k, |c k|
  have hl := T.action_lower c (ρ := c j) (d := 2*d) hA (by unfold d; linarith [hb j hc]) hg
  have hu := Real.tendsto_exp_atTop.comp ((T.re_large j 0).const_mul_atTop hp)
  filter_upwards [hl.filter_mono ha,((T.layer_phase c hc t hp).filter_mono ha),
    hv.filter_mono ha,(hu.eventually_ge_atTop 1).filter_mono ha,
    (hu.eventually_ge_atTop ((L'+1)/ε)).filter_mono ha,T.breadth_pos hi 0 t] with x hl hw hv hu hh hz
  let z := T.layer c Finset.univ x + G x
  let E := Real.exp (d*T.re j x)
  change 1 ≤ E at hu
  change (L'+1)/ε ≤ E at hh
  have hr : E*E ≤ Real.exp z.re := by
    unfold E z
    rw [← Real.exp_add,Real.exp_le_exp,T.layer_split c hc.2,add_assoc,← two_mul,← mul_assoc]
    exact hl
  have hy : |z.im| ≤ (L'+1)*E*T.breadth t x := by
    rw [show z.im = (T.layer c Finset.univ x).im + (G x).im from rfl]
    change _ ≤ L'*(E*T.breadth t x) at hw
    exact (abs_add_le _ _).trans (by linarith [mul_le_mul_of_nonneg_right hu hz.le])
  change |(Complex.exp (-z)).im| ≤ _
  rw [Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),Complex.neg_re,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ |z.im| := by simpa using Real.abs_sin_le_abs (x := (-z).im)
    _ ≤ _ := hy
    _ ≤ E*E*(ε*T.breadth t x) := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh) (mul_nonneg (zero_le_one.trans hu) hz.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (mul_nonneg he.le hz.le)

end Hilbert16.Flags.Layout.Moving
