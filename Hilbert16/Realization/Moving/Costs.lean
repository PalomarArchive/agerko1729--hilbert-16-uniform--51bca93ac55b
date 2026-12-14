module

public import Hilbert16.Realization.Moving.Order
public import Hilbert16.Realization.Moving.Amplify

@[expose] public section

/-! On a finite sum it suffices to retain the cost of a largest
summand, after weakening the common rate. This permits one varying
support throughout the moving-path argument. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable [m.NeBot] {K c ρ R r Y W : ℝ} {x : β × ℂ}

lemma request (he : 0 < ε) (K' : ℝ) : ∃ K ≥ K', Request T.M 2 U ε 1 K T.N := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  obtain ⟨K,h⟩ := (T.D x).request he 1
  rw [(T.common x).1,(T.common x).2] at h
  exact ⟨max K K',le_max_right _ _,h.larger he (le_max_left _ _)⟩

lemma compare (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (hK : Request T.M 2 U ε 1 K T.N)
    (hc : 0 < c) (hρ : 0 < ρ) (hR : 0 ≤ R) (hr : 0 < r) (hY : 0 ≤ Y) :
    ∀ᶠ x in m, ∀ z : ℂ, T.stage 0 x ≤ z.re → ∀ W, (T.D x).Allowed (prev i) ε z W →
      ∃ X, L.CostBounds (T.a x) (T.b x) T.M K (-T.stage 0 x) c ρ R r Y i z X W := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hM : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  obtain ⟨t,_,ht⟩ := hK.comparisons (L := L) (A := A) hM hc hρ hR hr hY
  filter_upwards [T.adjusted hi he t] with x hx z hz W hw
  obtain ⟨j,X,hj,hs,hf⟩ := TestPath.Allowed.form hi hw
  exact ⟨X,ht hx j hj z ⟨by simpa using hz,hs.2⟩ _ _ hf⟩

lemma cost (i k O) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (hY : 0 ≤ Y) :
    ∀ᶠ x in T.points k O, ∀ W, (T.D x.1).Allowed i ε x.2 W →
      0 < W ∧ 0 ≤ (T.Z i x).re ∧ x.2.re ≤ T.val i x ∧
      Y*(1+(T.Z i x).re+T.val i x) ≤ r*W := by
  by_cases hi : i = Fin.last n
  · subst i
    exact Eventually.of_forall fun _ _ h => h.last.elim
  obtain ⟨j,hj,rfl⟩ := TestPath.exists_prev hi
  obtain ⟨K,_,hK⟩ := T.request he.1 0
  have h := T.compare hj he hK one_pos one_pos (le_refl 0) hr hY
  filter_upwards [(T.anchor k O).eventually h,T.here k O] with x h hx W hw
  obtain ⟨X,H⟩ := h _ ((T.stage_mono (Nat.zero_le k) _).trans hx.2) _ hw
  obtain ⟨v,_,hv,hs,_⟩ := TestPath.Allowed.form hj hw
  let D := T.D x.1
  have hh := (D.along j hj).floor x.2.re hs.1
  exact ⟨(Real.exp_pos _).trans_le H.envelope,D.nonneg (D.sector_mono hv hs),
    le_trans (by linarith [Real.add_one_le_exp x.2.re]) hh,H.growth⟩

def LocalCost (i : Fin (n+1)) (ε r : ℝ) (x : β × ℂ) (v : ℂ) :=
  v = 0 ∨ ∃ W, (T.D x.1).Allowed i ε x.2 W ∧ ‖v‖ ≤ Real.exp (-r*W)

def Costs (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∃ ε ∈ Ioc (0:ℝ) 1, ∃ r > 0, ∀ᶠ x in T.points k O, T.LocalCost i ε r x (G x)

variable {T}

omit [m.NeBot] in
lemma Costs.zero (h : G =ᶠ[T.points k O] 0) : T.Costs i k O G :=
  ⟨1,⟨one_pos,le_rfl⟩,1,one_pos,h.mono fun _ he => .inl he⟩

omit [m.NeBot] in
lemma Costs.congr (h : T.Costs i k O G) (heq : G =ᶠ[T.points k O] F) : T.Costs i k O F := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  refine ⟨ε,he,r,hr,?_⟩
  filter_upwards [h,heq] with x h heq
  rwa [← heq]

omit [m.NeBot] in
lemma Costs.restrict (hg : T.Costs i k O G) (hv : T.points h P ≤ T.points k O) : T.Costs i h P G :=
  let ⟨ε,he,r,hr,hg⟩ := hg
  ⟨ε,he,r,hr,hg.filter_mono hv⟩

omit [m.NeBot] in
lemma Costs.extend (hg : T.Costs i k O G) (hz : ∀ᶠ x in T.points k P, x.2 ∉ O x.1 → G x = 0) :
    T.Costs i k P G := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  refine ⟨ε,he,r,hr,?_⟩
  filter_upwards [T.points_on hg P,hz] with x hh hz
  by_cases h : x.2 ∈ O x.1
  · exact hh h
  · exact .inl (hz h)

omit [m.NeBot] in
lemma Costs.lower (h : T.Costs i k (T.core i δ) G) (hd : δ ∈ Ioc (0:ℝ) 1) (hj : j ≤ i) :
    T.Costs j k (T.core i δ) G := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  refine ⟨min ε δ,⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩,r,hr,?_⟩
  filter_upwards [h,T.here _ _] with x h hx
  rcases h with h | ⟨W,hW,hh⟩
  · exact .inl h
  exact .inr ⟨W,hW.shift hj (min_le_left _ _) (fun _ =>
    (min_le_right _ _).trans (((T.D x.1).core_iff hd).mp hx.1).2),hh⟩

lemma Costs.envelope (h : T.Costs i k O (delta G)) : T.Envelope k O G := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  intro R
  filter_upwards [h,T.cost i k O he hr (show 0 ≤ |R|+1 by positivity),
    (T.val_large i k O).eventually_ge_atTop 0] with x h h₁ hv
  rcases h with hz | ⟨W,hW,hh⟩
  · rw [hz,norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨_,hz,hu,h₁⟩ := h₁ W hW
  exact hh.trans (Real.exp_le_exp.mpr (by linarith [le_abs_self R,mul_nonneg (abs_nonneg R) (add_nonneg hz hv)]))

lemma Costs.mul (hg : T.Costs i k O G) (hf : T.Growth i k O F) : T.Costs i k O (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨C,hc,K,hk,hf⟩ := hf
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k O he (half_pos hr) (add_nonneg hc hk),
    (T.val_large i k O).eventually_ge_atTop 0] with x hg hf ht hv
  rcases hg with hz | ⟨W,hW,hh⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hh (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]

lemma LocalCost.double (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ≤ ε) (hr : c < r) (i k O) :
    ∀ᶠ x in T.points k O, ∀ v w : ℂ, T.LocalCost i ε r x v → ‖w‖ ≤ ‖v‖+‖v‖ → T.LocalCost i δ c x w := by
  filter_upwards [T.cost i k O he (sub_pos.mpr hr) (zero_le_one : (0:ℝ) ≤ 1),
    (T.val_large i k O).eventually_ge_atTop 0] with x hh hv v w h hw
  rcases h with rfl | ⟨W,hW,h⟩
  · exact .inl (by simpa using hw)
  obtain ⟨_,hz,_,hh⟩ := hh W hW
  refine .inr ⟨W,hW.shift le_rfl hd (fun h => h.false.elim),?_⟩
  exact hw.trans ((add_le_add h h).trans ((TestPath.two_exp _).trans (Real.exp_le_exp.mpr (by linarith))))

lemma Costs.add (hg : T.Costs i k O G) (hf : T.Costs i k O F) : T.Costs i k O (G+F) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨δ,hd,s,hs,hf⟩ := hf
  have hc := half_lt_self (lt_min hr hs)
  refine ⟨min ε δ,⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩,min r s/2,half_pos (lt_min hr hs),?_⟩
  filter_upwards [hg,hf,LocalCost.double (T := T) he (min_le_left ε δ) (hc.trans_le (min_le_left _ _)) i k O,
    LocalCost.double (T := T) hd (min_le_right ε δ) (hc.trans_le (min_le_right _ _)) i k O] with x hg hf h₁ h₂
  have ht := norm_add_le (G x) (F x)
  rcases le_total ‖G x‖ ‖F x‖ with h | h
  · exact h₂ _ _ hf (ht.trans (add_le_add_left h _))
  · exact h₁ _ _ hg (ht.trans (add_le_add_right h _))

end Hilbert16.Flags.Layout.Moving
