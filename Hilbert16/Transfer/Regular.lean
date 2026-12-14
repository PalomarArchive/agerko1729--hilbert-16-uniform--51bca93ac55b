module

public import Hilbert16.Transfer.One.Action

@[expose] public section

/-! Finite arithmetic of regular bands. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open CauchyGreen
variable {T} {C : ℝ}

lemma Growth.bounded (h : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C) : T.Growth i k O G :=
  ⟨0,le_rfl,|C|,abs_nonneg _,h.mono fun _ hx => hx.trans (by
    rw [zero_mul,zero_add]; linarith [Real.add_one_le_exp |C|,le_abs_self C])⟩

lemma Growth.subexponential (h : Expansion.Subexponential (T.points k O) (T.re i) G) : T.Growth i k O G := by
  obtain ⟨C,h⟩ := h _ one_pos
  refine ⟨1,zero_le_one,|C|,abs_nonneg _,?_⟩
  filter_upwards [h] with x h
  exact h.trans (Real.exp_le_exp.mpr (by unfold re; linarith [le_abs_self C]))

lemma Growth.add (hg : T.Growth i k O G) (hf : T.Growth i k O F) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Growth i k O (G+F) := by
  obtain ⟨C,hC,K,hK,hg⟩ := hg
  obtain ⟨D,hD,J,hJ,hf⟩ := hf
  refine ⟨C+D,by positivity,K+J+1,by positivity,?_⟩
  filter_upwards [hg,hf,hv] with x hg hf hv
  let X := (C+D)*(T.Z i x).re+(K+J)
  unfold re at hv
  have h₁ : ‖G x‖ ≤ Real.exp X := hg.trans (Real.exp_le_exp.mpr (by unfold X; linarith [mul_nonneg hD hv]))
  have h₂ : ‖F x‖ ≤ Real.exp X := hf.trans (Real.exp_le_exp.mpr (by unfold X; linarith [mul_nonneg hC hv]))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans
    ((TestPath.two_exp X).trans (Real.exp_le_exp.mpr (by unfold X; linarith)))

lemma Growth.pow (h : T.Growth i k O G) (r : ℕ) : T.Growth i k O (G^r) := by
  induction r with
  | zero => exact Growth.one (Eventually.of_forall fun _ => by simp)
  | succ r ih => rw [pow_succ]; exact h.mul ih

lemma Regular.zero : T.Regular i k O (0 : β × ℂ → ℂ) :=
  .of_hol (Eventually.of_forall fun _ => analyticAt_const) (Growth.one (Eventually.of_forall fun _ => by simp))

variable [m.NeBot]

lemma Regular.add (hg : T.Regular i k O G) (hf : T.Regular i k O F) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Regular i k O (G+F) := by
  refine ⟨?_,hg.growth.add hf.growth hv,(hg.costs.add hf.costs).congr ?_⟩
  · filter_upwards [hg.smooth,hf.smooth] with x hg hf using hg.add hf
  filter_upwards [hg.smooth,hf.smooth] with x hg hf
  exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm

lemma Regular.mul (hg : T.Regular i k O G) (hf : T.Regular i k O F) : T.Regular i k O (G*F) := by
  refine ⟨?_,hf.growth.mul hg.growth,((hf.costs.mul hg.growth).add (hg.costs.mul hf.growth)).congr ?_⟩
  · filter_upwards [hg.smooth,hf.smooth] with x hg hf using hg.mul hf
  filter_upwards [hg.smooth,hf.smooth] with x hg hf
  exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm

lemma Regular.sum {ι : Type*} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.Regular i k O (g j)) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Regular i k O (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Regular.zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) hv

end Hilbert16.Flags.Layout.Moving
