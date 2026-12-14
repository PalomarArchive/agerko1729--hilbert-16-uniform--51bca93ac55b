module

public import Hilbert16.Transfer.Slopes.Release

@[expose] public section

/-! On the real axis the size of a dependent logarithm
is controlled by the modulus at its leading child. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


lemma val_rewrite {x : β × ℂ} (hx : -B ≤ x.2.re) (h : L.dep i) :
    T.val i x = ∑ j, L.coeff i j * Real.exp (T.val j x) + (T.b x.1 i x.2.re).re := by
  let y : β × ℂ := (x.1,x.2.re)
  have ht (j) : T.logScale j y = T.val j x := (T.D x.1).ray j _ hx
  have hu (j) : T.re j y = Real.exp (T.val j x) := by
    change (Complex.exp (T.logScale j y)).re = _
    rw [ht,← Complex.ofReal_exp,Complex.ofReal_re]
  have hv := congrArg Complex.re (T.log_rewrite h y)
  simp only [ht,Complex.ofReal_re,Complex.add_re,T.layer_re,hu] at hv
  exact hv

lemma val_mono {x : β × ℂ} (hx : -B ≤ x.2.re) (hj : j ≤ i) : T.val j x ≤ T.val i x := by
  rcases hj.eq_or_lt with rfl|hj
  · rfl
  exact (sub_pos.mp ((T.D x.1).gapRate hj |>.pos hx)).le

lemma val_by_child {M : ℝ} (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (hi : L.dep i) :
    ∀ᶠ x in T.points 0 O, T.val i x ≤ Real.exp (2*T.val (L.child i) x) := by
  let S := ∑ j, |L.coeff i j|
  have hv := Real.tendsto_exp_atTop.comp (T.val_large (L.child i) 0 O)
  filter_upwards [T.here _ _,(T.anchor 0 _).eventually hb,hv.eventually_ge_atTop (S+1),
    hv.eventually_ge_atTop M] with x hx hm hv he
  have hu := (T.back _ _).le.trans hx.2
  let v := Real.exp (T.val (L.child i) x)
  have ha : (∑ j, L.coeff i j * Real.exp (T.val j x)) ≤ S*v := by
    unfold S
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : L.coeff i j = 0
    · simp [h]
    exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (T.val_mono hu (L.coeff_le_child h)))
      (Real.exp_pos _).le (abs_nonneg _)
  have hg := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hm.bounded _ (real_mem_window hu) _ hi))
  rw [T.val_rewrite hu hi,two_mul,Real.exp_add]
  change _ ≤ v*v
  change S+1 ≤ v at hv
  change M ≤ v at he
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ v from (Real.exp_pos _).le),hg,he,ha]

lemma val_negligible {M : ℝ} (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (hi : L.dep i)
    (hA : 0 < A) (hf : Buffers A (L.coeff i)) (N : ℕ) (C : ℝ) :
    ∀ᶠ x in T.points 0 (T.zone (L.child i)), C*T.val i x^N ≤ T.modulus i x := by
  let j := L.child i
  let c := L.coeff i
  let d := (c j - (∑ k ∈ Finset.Iio j, |c k|)/A)/4
  have hc : Head c j := L.head_child hi
  have hd : 0 < d := by unfold d; linarith [hf _ hc]
  have hl := T.action_lower c (ρ := c j) (d := 2*d) hA (by unfold d; linarith [hf _ hc]) (T.background_bound hb hi 0 j)
  have hp := (T.val_large j 0 (T.zone j)).eventually (Defects.poly_exp (2*N/d) 1 (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hl,T.val_by_child hb hi,(T.val_large i 0 _).eventually_ge_atTop 0,hp,T.re_exp j 0,
    (Real.tendsto_exp_atTop.comp ((T.re_large j 0).const_mul_atTop hd)).eventually_ge_atTop C] with x hl hv hn hp hu ht
  have ha : T.val i x^N ≤ Real.exp (d*T.re j x) := by
    rw [pow_one,one_div_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hd] at hp
    refine (pow_le_pow_left₀ hn hv N).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    change (N:ℝ)*(2*T.val j x) ≤ _
    linarith only [hp,mul_le_mul_of_nonneg_right hu hd.le]
  refine (mul_le_mul ht ha (pow_nonneg hn _) (Real.exp_pos _).le).trans ?_
  change Real.exp (d*T.re j x)*Real.exp (d*T.re j x) ≤ Real.exp (T.logScale i x).re
  rw [← Real.exp_add,Real.exp_le_exp,T.log_rewrite hi,T.layer_split c hc.2,add_assoc,← two_mul,← mul_assoc]
  exact hl

end Hilbert16.Flags.Layout.Moving
