module

public import Hilbert16.Transfer.Annular.Row

@[expose] public section

/-! Subexponential bounds with a fixed polynomial loss
at the real axis. On the collar there is no loss. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


def PoleSmall (i : Fin (n+1)) (v : β × ℂ → ℝ) :=
  ∃ N : ℕ, ∀ d > (0:ℝ), ∀ᶠ x in T.points 0 (T.annulus i), |x.2.im|^N * |v x| ≤ Real.exp (d*T.re i x)

namespace PoleSmall
variable {T} {v w : β × ℂ → ℝ}

lemma mono (h : T.PoleSmall i v) (hg : ∀ᶠ x in T.points 0 (T.annulus i), |w x| ≤ |v x|) :
    T.PoleSmall i w := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,fun d hd => ?_⟩
  filter_upwards [h d hd,hg] with x hx hg
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans hx

lemma const (C : ℝ) : T.PoleSmall i (fun _ => C) := by
  refine ⟨0,fun d hd => ?_⟩
  have hv := Real.tendsto_exp_atTop.comp ((T.re_large i 0).const_mul_atTop hd)
  filter_upwards [(hv.eventually_ge_atTop |C|).filter_mono (T.annulus_zone i 0)] with x hx
  rw [pow_zero,one_mul]
  exact hx

lemma mul (h : T.PoleSmall i v) (hg : T.PoleSmall i w) : T.PoleSmall i (v*w) := by
  obtain ⟨N,h⟩ := h
  obtain ⟨M,hg⟩ := hg
  refine ⟨N+M,fun d hd => ?_⟩
  filter_upwards [h _ (half_pos hd),hg _ (half_pos hd)] with x hx hg
  rw [Pi.mul_apply,abs_mul,pow_add,mul_mul_mul_comm]
  refine (mul_le_mul hx hg (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← add_mul,add_halves]

lemma pow (h : T.PoleSmall i v) (N : ℕ) : T.PoleSmall i (v^N) := by
  induction N with
  | zero => exact const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma modulus (hj : j ≤ i) : T.PoleSmall i (T.modulus j) := by
  have hh : T.PoleSmall i (T.modulus i) := by
    refine ⟨0,fun d hd => ?_⟩
    filter_upwards [(T.log_small i 0 hd).filter_mono (T.annulus_zone i 0)] with x hx
    rw [pow_zero,one_mul,abs_of_pos (show 0 < T.modulus i x from Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx
  rcases hj.eq_or_lt with rfl|hj
  · exact hh
  refine hh.mono ?_
  filter_upwards [(T.modulus_order hj zero_lt_one 0).filter_mono ((T.annulus_zone i 0).trans (T.sectors 0 i))] with x hx
  simpa only [Moving.modulus,abs_of_pos (Real.exp_pos _),one_mul] using hx

lemma inverse_height : T.PoleSmall i (fun x => |x.2.im|⁻¹) := by
  refine ⟨1,fun d hd => ?_⟩
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.annulus_zone i 0)] with x hx
  rw [pow_one,abs_inv,abs_abs]
  by_cases h : x.2.im = 0
  · rw [h,abs_zero,zero_mul]; exact (Real.exp_pos _).le
  rw [mul_inv_cancel₀ (abs_ne_zero.mpr h),Real.one_le_exp_iff]
  exact mul_nonneg hd.le hx

lemma growth (h : T.PoleSmall i v) (hg : ∀ᶠ x in T.points 0 (T.annulus i), ‖G x‖ ≤ v x) :
    T.PoleGrowth i 0 (T.annulus i) G := by
  obtain ⟨N,h⟩ := h
  refine ⟨N,1,zero_le_one,0,le_rfl,?_⟩
  filter_upwards [hg,h _ one_pos] with x hg hx
  rw [add_zero]
  exact (mul_le_mul_of_nonneg_left (hg.trans (le_abs_self _)) (by positivity)).trans hx

lemma collar [m.NeBot] (h : T.PoleSmall i v) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points 0 (T.collar i ε), |v x| ≤ Real.exp (δ*T.re i x) := by
  obtain ⟨N,h⟩ := h
  filter_upwards [(h _ (half_pos hd)).filter_mono (T.collar_annulus i 0 he),
    T.height_collar i 0 N he (half_pos hd)] with x hx hh
  refine (spend_height (abs_nonneg _) hh hx).trans_eq ?_
  rw [← add_mul,add_halves]

end PoleSmall
end Hilbert16.Flags.Layout.Moving
