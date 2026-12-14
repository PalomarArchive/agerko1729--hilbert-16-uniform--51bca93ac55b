module

public import Hilbert16.Transfer.Annular.Bound

@[expose] public section

/-! The central defect comparison pays for inverse height
losses even across a gap of unbounded exponential height. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}

variable [m.NeBot]

lemma height_cost_inner (hj : j ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (k N) :
    ∀ᶠ x in T.points k (T.annulus (prev j)), (T.D x.1).breadth (prev j) x.2 ≤ 1/8 →
      ∀ W, (T.D x.1).Allowed (prev j) ε x.2 W → 1 ≤ |x.2.im|^N * Real.exp (r*W) := by
  let i := prev j
  let b := Defects.exponent T.M (1/4) 1
  let c := min 1 b
  have hp : 0 < c := lt_min one_pos (Defects.exponent_pos _ _ _)
  obtain ⟨K,_,hK⟩ := T.request he.1 0
  have h := T.compare hj he hK (by norm_num : (0:ℝ) < 1/4) one_pos (le_refl 0) hr (le_refl 0)
  let O := T.annulus i
  have hh := (T.val_large j k O).eventually (Defects.poly_exp (4*4^N) (2*N) hp)
  filter_upwards [(T.anchor k O).eventually h,T.here _ _,hh] with x hm hx hpoly hv W hW
  let D := T.D x.1
  have hu := (T.back k _).le.trans hx.2
  have hz := (T.stage_mono (Nat.zero_le k) _).trans hx.2
  obtain ⟨X,H⟩ := hm _ hz _ hW
  let F := T.val i x
  let G := T.val j x
  have hb : Real.exp F/4 ≤ T.re i x := (D.near_center hu hv).2.1
  have hf : 0 ≤ F := (D.logRate _).pos hu |>.le
  have hg : 0 ≤ G-F := (D.gapRate (prev_lt hj)).pos hu |>.le
  have ht : T.re i x*Real.exp (b*(G-F)) ≤ r*W :=
    H.central x.2.re (by simpa using hz) (Real.exp F/4) (by change 1/4*Real.exp F ≤ _; linarith)
      (by rw [one_mul]; exact hb)
  have hv' : (4*G^2)^N ≤ Real.exp (r*W) := by
    have hd : Real.exp (c*G) ≤ Real.exp F * Real.exp (b*(G-F)) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) hf,
        mul_le_mul_of_nonneg_right (show c ≤ b from min_le_right _ _) hg]
    have hn := mul_le_mul_of_nonneg_right hb (Real.exp_pos (b*(G-F))).le
    rw [mul_pow,← pow_mul]
    change 4*4^N*G^(2*N) ≤ Real.exp (c*G) at hpoly
    linarith [Real.add_one_le_exp (r*W)]
  have he' := hx.1.2 j (prev_lt hj)
  change (1:ℝ)/4 ≤ |x.2.im| * (D.logRate j).speed x.2.re at he'
  have hD : (D.logRate j).speed x.2.re ≤ G^2 := (D.logRate _).upper_sq hu
  have hm : 1 ≤ |x.2.im| * (4*G^2) := by linarith [mul_le_mul_of_nonneg_left hD (abs_nonneg x.2.im)]
  calc
    _ ≤ (|x.2.im| * (4*G^2))^N := one_le_pow₀ hm
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv' (by positivity)

theorem height_cost (i k N) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) :
    ∀ᶠ x in T.points k (T.annulus i), ∀ W, (T.D x.1).Allowed i ε x.2 W →
      1 ≤ |x.2.im|^N * Real.exp (r*W) := by
  by_cases hi : i = Fin.last n
  · subst i; exact Eventually.of_forall fun _ _ h => h.last.elim
  obtain ⟨j,hj,rfl⟩ := TestPath.exists_prev hi
  filter_upwards [T.height_cost_inner hj he hr k N,
    (T.height_bound _ _ N one_pos).filter_mono (T.annulus_zone (prev j) k),
    T.cost (prev j) k _ he hr zero_le_one,(T.val_large (prev j) k _).eventually_ge_atTop 0]
      with x h₁ h₂ ht hv W hW
  by_cases h : (T.D x.1).breadth (prev j) x.2 ≤ 1/8
  · exact h₁ h W hW
  have hh := (ht W hW).2.2.2
  refine (h₂ (le_of_not_ge h)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  unfold re
  linarith

variable {T}

lemma Costs.pole_mul (hg : T.Costs i k (T.annulus i) G) (hf : T.PoleGrowth i k (T.annulus i) F) :
    T.Costs i k (T.annulus i) (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨N,C,hc,K,hk,hf⟩ := hf
  have hq : 0 < r/4 := by positivity
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k _ he hq (add_nonneg hc hk),T.height_cost i k N he hq,
    (T.val_large i k _).eventually_ge_atTop 0] with x hg hf ht hh hv
  rcases hg with hz | ⟨W,hW,hg⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  have hu := spend_height (norm_nonneg _) (hh W hW) hf
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hu hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,re]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]

end Hilbert16.Flags.Layout.Moving
