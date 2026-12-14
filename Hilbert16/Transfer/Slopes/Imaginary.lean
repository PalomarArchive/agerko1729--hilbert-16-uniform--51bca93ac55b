module

public import Hilbert16.Transfer.Slopes.Saturated

@[expose] public section

/-! The imaginary displacement of a lower action costs at
most a subexponential factor at the scale of its head. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


lemma speed_exp (i k) : ∀ᶠ x in T.points k (T.zone i), 2*T.speed i x ≤ T.modulus i x := by
  have hp := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp 2 2 (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [T.here _ _,hp,T.re_exp i k] with x hx hp hv
  have ha : T.speed i x ≤ T.val i x ^ 2 := ((T.D x.1).logRate i).upper_sq ((T.back _ _).le.trans hx.2)
  rw [one_div_mul_eq_div] at hp
  rw [T.modulus_eq]
  exact (mul_le_mul_of_nonneg_left ha two_pos.le).trans (hp.trans (hv.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))))

lemma Z_phase (hj : j ≤ i) (t : Fin (n+1)) (hd : 0 < δ) :
    ∀ᶠ x in T.points 0 (T.zone i), |(T.Z j x).im| ≤ Real.exp (δ*T.re i x)*T.breadth t x := by
  have hg := (T.sectors 0 i).trans (T.nested_log hj 0)
  have ha : ∀ᶠ x in T.points 0 (T.zone i), T.modulus j x ≤ T.modulus i x := by
    rcases hj.eq_or_lt with rfl | hj
    · exact .of_forall fun _ => le_rfl
    simpa only [one_mul] using (T.modulus_order hj zero_lt_one 0).filter_mono (T.sectors 0 _)
  filter_upwards [T.here _ _,(T.phase_range j 0).filter_mono hg,T.log_small i 0 (half_pos hd),ha,
    T.speed_exp i 0,(T.speed_large t 0 _).eventually_ge_atTop 1] with x hx hv hl ha hs ht
  have hb : T.breadth j x ≤ |x.2.im| * T.speed i x :=
    (T.D x.1).breadth_mono ((T.back _ _).le.trans hx.2) hj
  have hp : |x.2.im| ≤ T.breadth t x := le_mul_of_one_le_right (abs_nonneg _) ht
  have he : T.modulus i x ≤ Real.exp (δ/2*T.re i x) := Real.exp_le_exp.mpr hl
  have hh : |(T.logScale j x).im| ≤ Real.exp (δ/2*T.re i x)*T.breadth t x := calc
    _ ≤ 2*T.breadth j x := hv.2
    _ ≤ (2*T.speed i x)*|x.2.im| := by linarith
    _ ≤ _ := mul_le_mul (hs.trans he) hp (abs_nonneg _) (Real.exp_pos _).le
  change |(Complex.exp (T.logScale j x)).im| ≤ _
  rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul (ha.trans he) (Real.abs_sin_le_abs.trans hh) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, ← add_mul, add_halves]

lemma layer_phase (c : Fin (n+1) → ℝ) (hc : Head c i) (t : Fin (n+1)) (hd : 0 < δ) :
    ∀ᶠ x in T.points 0 (T.zone i),
      |(T.layer c Finset.univ x).im| ≤ (∑ j, |c j|)* (Real.exp (δ*T.re i x)*T.breadth t x) := by
  have ha (j : Fin (n+1)) : ∀ᶠ x in T.points 0 (T.zone i),
      |((c j:ℂ)*T.Z j x).im| ≤ |c j| * (Real.exp (δ*T.re i x)*T.breadth t x) := by
    rcases le_or_gt j i with hj | hj
    · filter_upwards [T.Z_phase hj t hd] with x hx
      simpa [Complex.mul_im,abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg (c j))
    simp [hc.2 j hj]
  filter_upwards [eventually_all.mpr ha] with x hx
  rw [layer,Complex.im_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hx j)

end Hilbert16.Flags.Layout.Moving
