module

public import Hilbert16.Transfer.Tree.Annulus

@[expose] public section

/-! Polynomial growth in the inverse height at a transition
between levels of possibly incomparable exponential size. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}


def PoleGrowth (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) :=
  ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0,
    ∀ᶠ x in T.points k O, |x.2.im|^N * ‖G x‖ ≤ Real.exp (H*T.re i x+K)

structure PoleRegular (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.PoleGrowth i k O G
  costs : T.Costs i k O (delta G)

lemma height_small (i k) : ∀ᶠ x in T.points k (T.zone i), |x.2.im| ≤ 1 :=
  (T.here _ _).mono fun x hx => ((T.D x.1).sector_window ((T.D x.1).zone_sector _ hx.1)).2.le

variable {T}

lemma Growth.pole (h : T.Growth i k O G) : T.PoleGrowth i k O G := by
  obtain ⟨H,hH,K,hK,h⟩ := h
  exact ⟨0,H,hH,K,hK,by simpa only [pow_zero,one_mul,re] using h⟩

lemma Regular.pole (h : T.Regular i k O G) : T.PoleRegular i k O G :=
  ⟨h.smooth,h.growth.pole,h.costs⟩

lemma PoleGrowth.restrict (h : T.PoleGrowth i k O G) (hv : T.points t P ≤ T.points k O) :
    T.PoleGrowth i t P G :=
  let ⟨N,H,hH,K,hK,h⟩ := h
  ⟨N,H,hH,K,hK,h.filter_mono hv⟩

lemma PoleRegular.restrict (h : T.PoleRegular i k O G) (hv : T.points t P ≤ T.points k O) :
    T.PoleRegular i t P G :=
  ⟨h.smooth.filter_mono hv,h.growth.restrict hv,h.costs.restrict hv⟩

lemma PoleGrowth.mul (hg : T.PoleGrowth i k O G) (hf : T.PoleGrowth i k O F) :
    T.PoleGrowth i k O (G*F) := by
  obtain ⟨N,H,hH,K,hK,hg⟩ := hg
  obtain ⟨M,C,hC,D,hD,hf⟩ := hf
  refine ⟨N+M,H+C,by positivity,K+D,by positivity,?_⟩
  filter_upwards [hg,hf] with x hg hf
  rw [Pi.mul_apply,norm_mul,pow_add,mul_mul_mul_comm]
  refine (mul_le_mul hg hf (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

lemma PoleGrowth.add (hg : T.PoleGrowth i k O G) (hf : T.PoleGrowth i k O F)
    (ho : T.points k O ≤ T.points k (T.zone i)) : T.PoleGrowth i k O (G+F) := by
  obtain ⟨N,H,hH,K,hK,hg⟩ := hg
  obtain ⟨M,C,hC,D,hD,hf⟩ := hf
  refine ⟨max N M,H+C,by positivity,K+D+1,by positivity,?_⟩
  filter_upwards [hg,hf,(T.height_small _ _).filter_mono ho,
    ((T.re_large _ _).eventually_ge_atTop 0).filter_mono ho] with x hg hf ht hx
  let Y := (H+C)*T.re i x+(K+D)
  have hh (n) (hn : n ≤ max N M) (z : ℂ) (J : ℝ) (hj : J ≤ Y)
      (hz : |x.2.im|^n * ‖z‖ ≤ Real.exp J) : |x.2.im|^(max N M) * ‖z‖ ≤ Real.exp Y :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) ht hn) (norm_nonneg _)).trans hz).trans
      (Real.exp_le_exp.mpr hj)
  have he := hh _ (le_max_left _ _) _ _ (by unfold Y; linarith [mul_nonneg hC hx]) hg
  have hv := hh _ (le_max_right _ _) _ _ (by unfold Y; linarith [mul_nonneg hH hx]) hf
  refine (mul_le_mul_of_nonneg_left (norm_add_le (G x) (F x)) (by positivity)).trans ?_
  rw [mul_add]
  exact ((add_le_add he hv).trans (TestPath.two_exp Y)).trans_eq (by unfold Y; congr 1; ring)

end Hilbert16.Flags.Layout.Moving
