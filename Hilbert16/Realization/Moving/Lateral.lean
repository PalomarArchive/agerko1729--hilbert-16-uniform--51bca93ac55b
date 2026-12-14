module

public import Hilbert16.Realization.Moving.Amplify

@[expose] public section

/-! The two lateral coefficients of a left-clear leaf. A bounded
holomorphic multiplier suppresses the opposite edge. Its parameter
is chosen after the desired precision, before the anchors recede. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {c c' : ℂ} {σ : ℝ}

def half (k : ℕ) (O : β → Set ℂ) (i : Fin (n+1)) (σ : ℝ) :=
  T.points k O ⊓ 𝓟 {x | 0 ≤ σ * T.angle i x}

lemma unite {P : β × ℂ → Prop} (h₁ : ∀ᶠ x in T.half k O i 1, P x)
    (h₂ : ∀ᶠ x in T.half k O i (-1), P x) : ∀ᶠ x in T.points k O, P x := by
  filter_upwards [eventually_inf_principal.mp h₁,eventually_inf_principal.mp h₂] with x h₁ h₂
  rcases le_total 0 (T.angle i x) with h | h
  · exact h₁ (by simpa using h)
  · exact h₂ (by simpa using h)

lemma ray_half (k i σ) (he : ε ∈ Ioc (0:ℝ) 1) (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage k x ≤ u x) :
    Tendsto (fun x => (x,(u x:ℂ))) m (T.half k (T.core i ε) i σ) := by
  intro S hS
  change ∀ᶠ x in m, (x,(u x:ℂ)) ∈ S
  filter_upwards [T.every.mp (eventually_inf_principal.mp hS),hu] with x hs hu
  have hb := (T.back k x).le.trans hu
  apply hs _ (((T.D x).core_iff he).mpr ⟨(T.D x).ray_sector i hb,he.2.trans ((T.D x).ray_margin i hb)⟩) hu
  simp [angle,(T.D x).ray i _ hb]

lemma edge_far (he : ε ∈ Ioc (0:ℝ) 1) {x : β × ℂ} (hx : x.2 ∈ T.edge i ε x.1) :
    1/2 ≤ |T.angle i x| := by
  let D := T.D x.1
  have hs := D.core_sector _ he hx.1
  have hm := D.core_edge he hx.1 hx.2
  have hh := (cos_right_angle (abs_nonneg _) hs.2.2).1
  rw [Real.cos_abs] at hh
  change (Real.pi/2 - |T.angle i x|)/2 ≤ Real.cos (T.angle i x) at hh
  have hd := (D.shape i).at_height hs.1
  change L.rate _ _ i x.2.re * Real.cos (T.angle i x) = ε at hm
  by_contra! h
  have hc : 1/2 ≤ Real.cos (T.angle i x) := by linarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right hd.large (le_trans (by norm_num) hc),he.2]

variable {T}

theorem Estimate.lateral [m.NeBot] (h : T.Estimate i k (T.core i ε) G) (he : ε ∈ Ioc (0:ℝ) 1)
    (hσ : |σ| = 1) (hb : ∃ K ≥ 0, ∀ᶠ x in T.points k (T.edge i ε), ‖G x-c‖ ≤ Real.exp K)
    (hl : Tendsto G (T.half k (T.edge i ε) i σ) (𝓝 c)) :
    Tendsto G (T.half (k+1) (T.core i ε) i σ) (𝓝 c) := by
  obtain ⟨K,hK,hb⟩ := hb
  suffices ht : Tendsto (fun x => G x-c) (T.half (k+1) (T.core i ε) i σ) (𝓝 0) by
    simpa using ht.add_const c
  refine Maximum.norm_tendsto_of_orders fun r hr => ?_
  let w := r+TestPath.shiftLoss B
  have hw : 0 ≤ w := add_nonneg hr (TestPath.shiftLoss_nonneg B)
  let t := 4*(w+K)
  have ht : 0 ≤ t := by unfold t; positivity
  let u := w+t/8
  let v := t*σ
  have hzone (k : ℕ) := (T.here k (T.zone i)).filter_mono (T.core_zone i k he)
  have heq (x : β × ℂ) (hx : x.2 ∈ T.zone i x.1) : |v*T.proxyAngle i x - v*T.angle i x| ≤ t/8 := by
    rw [← mul_sub,abs_mul,show |v| = t by rw [show v = t*σ from rfl,abs_mul,hσ,abs_of_nonneg ht,mul_one]]
    linarith [mul_le_mul_of_nonneg_left (T.angle_error hx) ht]
  let g := T.multiplier i u v * (fun x => G x-c)
  have hh : ∀ᶠ x in T.points k (T.edge i ε), ‖g x‖ ≤ Real.exp 0 := by
    have ha := (Metric.tendsto_nhds.mp hl) (Real.exp (-(u+3*|v|))) (Real.exp_pos _)
    filter_upwards [T.here _ _,(hzone k).filter_mono (T.edge_core _ _ _),hb,eventually_inf_principal.mp ha] with x hx hz hb ha
    rw [show g x = _ * (G x-c) from rfl,norm_mul]
    by_cases hd : 0 ≤ σ * T.angle i x
    · specialize ha hd
      rw [dist_eq_norm] at ha
      have hh := T.multiplier_le u v hz.1
      exact (mul_le_mul hh ha.le (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add,add_neg_cancel])
    have hs := T.edge_far he hx.1
    have hm : σ*T.angle i x ≤ -1/2 := by
      have heq : |σ*T.angle i x| = |T.angle i x| := by rw [abs_mul,hσ,one_mul]
      rw [abs_of_neg (lt_of_not_ge hd)] at heq
      linarith
    rw [T.norm_multiplier]
    refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hm ht
    have hh := (abs_le.mp (heq x hz.1)).2
    unfold v u t at *
    linarith
  have hs := (h.amplify he u v c).shift he le_rfl hh
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hs,hzone (k+1)] with x hs hz hx
  rw [Pi.mul_apply,norm_mul,T.norm_multiplier,zero_add] at hs
  have hv : 0 ≤ v*T.angle i x := by unfold v; rw [mul_assoc]; exact mul_nonneg ht hx
  apply le_of_mul_le_mul_left _ (Real.exp_pos (u+v*T.proxyAngle i x))
  rw [← Real.exp_add]
  exact hs.trans (Real.exp_le_exp.mpr (by unfold u w; linarith [(abs_le.mp (heq x hz.1)).1]))

/-- Identification on the ray and uniform convergence even at
targets tending to either lateral boundary. -/
theorem Estimate.limit [m.NeBot] (h : T.Estimate i k (T.core i ε) G) (he : ε ∈ Ioc (0:ℝ) 1)
    (h₁ : Tendsto G (T.half k (T.edge i ε) i 1) (𝓝 c))
    (h₂ : Tendsto G (T.half k (T.edge i ε) i (-1)) (𝓝 c')) :
    c = c' ∧ Tendsto G (T.points (k+1) (T.core i ε)) (𝓝 c) := by
  have hb (v : ℂ) : ∃ K ≥ 0, ∀ᶠ x in T.points k (T.edge i ε), ‖G x-v‖ ≤ Real.exp K := by
    let K := max ‖c-v‖ ‖c'-v‖
    refine ⟨K,(norm_nonneg _).trans (le_max_left _ _),T.unite (i := i) ?_ ?_⟩
    · exact (h₁.sub_const v).norm.eventually (eventually_le_nhds (lt_of_le_of_lt
        (le_max_left _ _) (show K < Real.exp K by linarith [Real.add_one_le_exp K])))
    · exact (h₂.sub_const v).norm.eventually (eventually_le_nhds (lt_of_le_of_lt
        (le_max_right _ _) (show K < Real.exp K by linarith [Real.add_one_le_exp K])))
  have h₃ := h.lateral he (by simp) (hb c) h₁
  have h₄ := h.lateral he (by simp) (hb c') h₂
  have ht (σ : ℝ) := T.ray_half (k+1) i σ he (T.stage (k+1)) (Eventually.of_forall fun _ => le_rfl)
  have heq := tendsto_nhds_unique (h₃.comp (ht _)) (h₄.comp (ht _))
  subst c'
  exact ⟨rfl,fun _ hs => T.unite (h₃.eventually hs) (h₄.eventually hs)⟩

end Hilbert16.Flags.Layout.Moving
