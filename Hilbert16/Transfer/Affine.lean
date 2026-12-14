module

public import Hilbert16.Transfer.Buffer

@[expose] public section

/-! Affine actions on a test. On the whole band the real
comparison uses its fixed buffer. On each good collar the
constant in the comparison can be made arbitrarily small. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


variable (c : Fin (n+1) → ℝ) (S : Finset (Fin (n+1))) {R ρ : ℝ}

def layer (x : β × ℂ) := ∑ j ∈ S, (c j:ℂ) * T.Z j x

def action (i : Fin (n+1)) (ρ : ℝ) (G : β × ℂ → ℂ) (x : β × ℂ) :=
  ρ * T.Z i x + (T.layer c (Finset.Iio i) x + G x)

lemma layer_re (x) : (T.layer c S x).re = ∑ j ∈ S, c j * T.re j x := by
  simp [layer,Complex.re_sum,Complex.mul_re,re]

lemma action_re (i ρ G x) : (T.action c i ρ G x).re =
    ρ * T.re i x + (T.layer c (Finset.Iio i) x).re + (G x).re := by
  simp [action,Complex.mul_re,re,add_assoc]

lemma layer_real_le {x} {Y : ℝ} (h : ∀ j ∈ S, |T.re j x| ≤ Y) :
    |(T.layer c S x).re| ≤ (∑ j ∈ S, |c j|) * Y := by
  rw [T.layer_re,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)))

lemma layer_le {x} {Y : ℝ} (h : ∀ j ∈ S, T.modulus j x ≤ Y) :
    ‖T.layer c S x‖ ≤ (∑ j ∈ S, |c j|) * Y := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← T.modulus_eq]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

lemma nested_log (hj : j ≤ i) (k) : T.points k (T.sector i) ≤ T.points k (T.sector j) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).sector_mono hj hx.1)

lemma Z_hol (T : L.Moving m A B U p) (hj : j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.sector i), AnalyticAt ℂ (sectionAt x.1 (T.Z j)) x.2 :=
  (T.here _ _).mono fun x h => ((T.D x.1).hol ((T.D x.1).sector_mono hj h.1)).cexp

lemma layer_hol (T : L.Moving m A B U p) (h : ∀ j ∈ S, c j ≠ 0 → j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.sector i), AnalyticAt ℂ (sectionAt x.1 (T.layer c S)) x.2 := by
  filter_upwards [T.here _ _] with x hx
  refine Finset.analyticAt_fun_sum S fun j hj => ?_
  by_cases ht : c j = 0
  · simp only [ht,Complex.ofReal_zero,zero_mul]; exact analyticAt_const
  exact analyticAt_const.mul ((T.D x.1).hol ((T.D x.1).sector_mono (h j hj ht) hx.1)).cexp

lemma modulus_order (hj : j < i) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.sector i), T.modulus j x ≤ δ*T.modulus i x := by
  filter_upwards [T.log_error i k,(T.log_error j k).filter_mono (T.nested_log hj.le k),
    (T.gap_large hj k _).eventually_ge_atTop (2 - Real.log δ)] with x hi hj hv
  unfold modulus
  rw [← Real.exp_log hd,← Real.exp_add,Real.exp_le_exp]
  change 2 - Real.log δ ≤ T.val i x - T.val j x at hv
  linarith [(abs_le.mp hi).1,(abs_le.mp hj).2]

lemma modulus_sector (i k) : Tendsto (T.modulus i) (T.points k (T.sector i)) atTop := by
  apply Real.tendsto_exp_atTop.comp
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [T.log_error i k,(T.val_large i k _).eventually_ge_atTop (M+1)] with x hw hv
  linarith [(abs_le.mp hw).1]

lemma layer_order (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.sector i), ‖T.layer c (Finset.Iio i) x‖ ≤ δ*T.modulus i x := by
  let S := Finset.Iio i
  let C := ∑ j ∈ S, |c j|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.sector i), ∀ j ∈ S,
      T.modulus j x ≤ (δ/(C+1))*T.modulus i x :=
    (eventually_all_finset S).mpr fun _ hj => T.modulus_order (Finset.mem_Iio.mp hj) (by positivity) k
  filter_upwards [h] with x h
  refine (T.layer_le c S h).trans ?_
  change C*(δ/(C+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (Real.exp_pos _).le
  linarith

lemma layer_buffer (hA : 0 < A) (i k) : ∀ᶠ x in T.points k (T.zone i),
    |(T.layer c (Finset.Iio i) x).re| ≤ ((∑ j ∈ Finset.Iio i, |c j|)/A) * T.re i x := by
  let S := Finset.Iio i
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S, 0 ≤ T.re j x :=
    (eventually_all_finset S).mpr fun j hj => (T.nonneg k j).filter_mono
      ((T.sectors k i).trans (T.nested_log (Finset.mem_Iio.mp hj).le k))
  filter_upwards [h,T.buffer i k] with x h ht
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply T.layer_real_le
  intro j hj
  rw [abs_of_nonneg (h j hj)]
  exact (Finset.single_le_sum h hj).trans ((le_div_iff₀ hA).mpr (by rw [mul_comm]; exact ht))

lemma layer_core (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.core i ε), |(T.layer c (Finset.Iio i) x).re| ≤ δ*T.re i x := by
  let S := Finset.Iio i
  let C := ∑ j ∈ S, |c j|
  have hs := T.core_sector i k he
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.core i ε), ∀ j ∈ S,
      |T.re j x| ≤ (δ/(C+1))*T.re i x := by
    refine (eventually_all_finset S).mpr fun j hj => ?_
    have ht := Finset.mem_Iio.mp hj
    filter_upwards [T.core_order ht he (show 0 < δ/(C+1) by positivity) k,
      (T.nonneg k j).filter_mono (hs.trans (T.nested_log ht.le k))] with x h hn
    exact (abs_of_nonneg hn).le.trans h
  filter_upwards [h,(T.nonneg k i).filter_mono hs] with x h hn
  refine (T.layer_real_le c S h).trans ?_
  change C*(δ/(C+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hn
  linarith

end Hilbert16.Flags.Layout.Moving
