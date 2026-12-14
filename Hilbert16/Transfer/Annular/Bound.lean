module

public import Hilbert16.Transfer.Annular.Guard

@[expose] public section

/-! Powers of the inverse height radius are subexponential
at the current scale. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}


lemma radius_bound (i k) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i),
      1 ≤ ((T.D x.1).logRate i).radius x.2.re ^ N * Real.exp (ε*T.re i x) := by
  have ht := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp (64^N/ε) (2*N) (by norm_num : (0:ℝ)<1/2))
  filter_upwards [T.re_exp i k,ht,T.here _ _] with x hx ht hu
  have hh := ((T.D x.1).logRate i).pos ((T.back _ _).le.trans hu.2)
  change 0 < T.val i x at hh
  change 1 ≤ (1/(64*T.val i x^2))^N * Real.exp (ε*T.re i x)
  rw [one_div,inv_pow,le_inv_mul_iff₀ (by positivity),mul_one,mul_pow,← pow_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ he,one_div_mul_eq_div] at ht
  linarith [mul_le_mul_of_nonneg_right hx he.le,Real.add_one_le_exp (ε*T.re i x)]

lemma height_bound (i k) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i), 1/8 ≤ (T.D x.1).breadth i x.2 →
      1 ≤ |x.2.im|^N * Real.exp (ε*T.re i x) := by
  filter_upwards [T.radius_bound i k N he,T.here _ _] with x hx hu hv
  let D := T.D x.1
  let g := D.logRate i
  have hh := (T.back _ _).le.trans hu.2
  have hp := g.radius_pos hh
  have hd := g.local_speed hh hh (by rw [sub_self]; exact hp.le)
  have ha : g.radius x.2.re ≤ |x.2.im| := by
    apply le_of_mul_le_mul_right _ (g.speed_pos hh)
    exact hd.trans ((by norm_num : (1:ℝ)/16 ≤ 1/8).trans hv)
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha _) (Real.exp_pos _).le)

lemma height_collar [m.NeBot] (i k N) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.collar i ε), 1 ≤ |x.2.im|^N * Real.exp (δ*T.re i x) := by
  filter_upwards [(T.height_bound i k N hd).filter_mono (T.collar_zone i k he),T.here _ _] with x hx hu
  exact hx ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans ((T.D x.1).collar_breadth ((T.back _ _).le.trans hu.2) he.2 hu.1))

omit T in
lemma spend_height {a b u v : ℝ} (h : 0 ≤ v) (h₁ : 1 ≤ u*Real.exp a) (h₂ : u*v ≤ Real.exp b) :
    v ≤ Real.exp (b+a) := by
  rw [Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ h,mul_le_mul_of_nonneg_right h₂ (Real.exp_pos a).le]

variable {T}

lemma PoleGrowth.self [m.NeBot] (h : T.PoleGrowth i k O G)
    (he : ε ∈ Ioc (0:ℝ) 1) (ho : T.points k (T.collar i ε) ≤ T.points k O) :
    T.Growth i k (T.collar i ε) G := by
  obtain ⟨N,H,hH,K,hK,h⟩ := h
  refine ⟨H+1,by positivity,K,hK,?_⟩
  filter_upwards [h.filter_mono ho,T.height_collar i k N he one_pos] with x hx ht
  refine (spend_height (norm_nonneg _) ht hx).trans_eq ?_
  unfold re; congr 1; ring

end Hilbert16.Flags.Layout.Moving
