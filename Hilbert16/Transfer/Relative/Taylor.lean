module

public import Hilbert16.Transfer.Relative.Collect

@[expose] public section

/-! Taylor estimates with a variable Cauchy radius. The
inverse radius and the supremum may lose powers of the
height away from the extraction collar. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer.Slow

variable {r M : β × ℂ → ℝ} {g : β × ℂ → ℂ → ℂ}
  {a d : ℝ} {edge : Filter (β × ℂ)} (he : T.Border i edge)
  (hf : ∀ᶠ x in edge, Taylor.Disc (g x) (r x) (M x))
  (hr : T.PoleSmall i r⁻¹) (hm : T.PoleSmall i M)
  (ha : 0 < a) (hz : Expansion.Estimate edge (T.re i) G a)
include he hf hr ha hz

lemma variable_radius : ∀ᶠ x in edge,
    ‖G x‖ / r x ≤ Real.exp (-(a/2)*T.re i x) ∧ ‖G x‖ / r x ≤ 1/2 := by
  obtain ⟨C,hC⟩ := hz
  have hp : 0 < a/4 := by positivity
  have hv := (T.re_large i 0).mono_left (he.zone)
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hv.const_mul_atTop (half_pos ha)))
  filter_upwards [hf,he.small hr hp,hC,(hv.const_mul_atTop hp).eventually_ge_atTop C,
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with x hf hr hz hb ht
  have hj : ‖G x‖ / r x ≤ Real.exp (-(a/2)*T.re i x) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul hz ((le_abs_self _).trans hr) (inv_nonneg.mpr hf.pos.le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  exact ⟨hj,hj.trans (by rw [neg_mul]; exact ht)⟩

include hm

theorem variable_taylor (d : ℝ) (N : ℕ) (hN : d+1 ≤ N*(a/2)) :
    Expansion.Estimate edge (T.re i)
      (fun x => g x (G x) - Taylor.expand (g x) N (G x)) d := by
  refine ⟨0,?_⟩
  filter_upwards [hf,T.variable_radius he hf hr ha hz,he.small ((PoleSmall.const 2).mul hm) one_pos,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (he.zone)] with x hf hz hm hv
  refine (hf.truncate hz.2 N).trans ((mul_le_mul ((le_abs_self _).trans hm)
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hf.pos.le) hz.1 N)
    (pow_nonneg (div_nonneg (norm_nonneg _) hf.pos.le) _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hN hv]

end Hilbert16.Flags.Layout.Moving
