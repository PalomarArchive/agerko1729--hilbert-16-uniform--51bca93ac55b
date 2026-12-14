module

public import Hilbert16.Realization.Propagation

@[expose] public section

/-! Terminal coefficients need no outer interpolation. Isolation on
a fixed contour gives a constant edge bound, so the divisor in
the inner maximum principle can be taken to vanish. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Expansion CauchyGreen Maximum

variable {G F : ℂ → ℂ}

def BoundedOnCollars (i : Fin (n+1)) (F : ℂ → ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, ∃ X, ∀ᶠ z in (D.collarData i).collars.points ε, ‖F z‖ ≤ Real.exp X

lemma bounded_child (h : D.BoundedOnCollars i F) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F := by
  filter_upwards [h,(D.collarData i).collars.bounds] with ε hh hv c hc
  obtain ⟨X,hX⟩ := hh
  refine ⟨X,?_⟩
  filter_upwards [hX,hv] with z hX hv
  exact hX.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv.1]))

lemma outer_child (hi : i ≠ 0) (h : D.Growth (prev i) (D.rim i) F) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F := by
  obtain ⟨C,hC,K,hK,hG⟩ := h
  filter_upwards [small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he c hc
  have hh : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := c/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (D.core_order (prev_lt hi) hh hd).filter_mono (D.collar_core i (full he))
  refine ⟨K,?_⟩
  filter_upwards [hG.filter_mono (D.collar_rim hi he),D.collarData i ε he.1,ht] with z hg hv ht
  have hv' : L.reScale a b i z ≤ L.junctionWeight a b i z.re := hv.2.2.trans
    (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  refine hg.trans (Real.exp_le_exp.mpr ?_)
  change _ ≤ K - -c * L.junctionWeight a b i z.re
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_left hv' (mul_nonneg hC hd.le),
    mul_le_mul_of_nonneg_right hδ hv.1]

theorem finish (he : ε ∈ Ioc (0:ℝ) 1) (hg : D.Regular i (D.core i ε) G)
    (hf : ∃ X, ∀ᶠ z in far (L.goodCollar a b i ε), ‖F z‖ ≤ Real.exp X)
    (hs : Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    ∃ J : Inner G, ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨c,hc,hs⟩ := hs
  let V := L.goodCollar a b i ε
  have hv := (junction_tendsto (D.rates i)).comp (far_re V)
  have hB : ∀ᶠ z in far V, ‖G z‖ ≤ Real.exp (max 0 X + 1) := by
    filter_upwards [hX,hs.absorb hv hc] with z hx hs
    simp only [Pi.sub_apply,neg_zero,zero_mul,Real.exp_zero] at hs
    have ht := norm_add_le (G z-F z) (F z)
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add (hs.trans (Real.one_le_exp (le_max_left _ _)))
      (hx.trans (Real.exp_le_exp.mpr (le_max_right _ _)))).trans (two_exp _))
  have H := D.junction_bounds (W := 0) he hg.smooth hg.defects hg.growth
    (fun _ _ => ⟨differentiableAt_const _,le_rfl⟩) ⟨max 0 X + 1,by positivity,
      hB.mono fun z hz _ => by simpa using hz⟩
  obtain ⟨c,hc,J,hJ⟩ := (D.innerBand i he).junction H
  have hzero : multiplyExp (-(0:ℂ → ℂ)) G = G := by ext; simp [multiplyExp]
  rw [← hzero]
  refine ⟨J.normalized,(eventually_gt_atTop c).mono fun u hu => ?_⟩
  change (u:ℂ) ∈ J.Ω
  rw [hJ]
  exact ⟨hu,by simpa using (D.levels i he).pos u (hc.trans hu.le)⟩

end Hilbert16.Flags.Layout.TestPath
