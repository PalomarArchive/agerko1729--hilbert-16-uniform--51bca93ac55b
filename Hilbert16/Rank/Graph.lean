module

public import Hilbert16.Rank.Cyclic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Eliminating graph coordinates in the rank computation

A local section for a submersion supplies transverse variations
satisfying all graph equations. It suffices to linearize the
mismatch identity along this section.
-/

open Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Cyclic

noncomputable section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem onto_prod (A : X →L[ℝ] Y) (B : X →L[ℝ] Z) (ha : Surjective A)
    (hb : ∀ z, ∃ x, A x = 0 ∧ B x = z) : Surjective (A.prod B) := by
  rintro ⟨y,z⟩
  obtain ⟨x,hx⟩ := ha y
  obtain ⟨u,hu,hv⟩ := hb (z-B x)
  exact ⟨x+u,Prod.ext (by simp [hx,hu]) (by simp [hv])⟩

theorem local_section {f : X → Y} {x : X} (hf : AnalyticAt ℝ f x)
    (hs : Surjective (fderiv ℝ f x)) :
    ∃ s : Y → X, s (f x) = x ∧ AnalyticAt ℝ s (f x) ∧ ∀ᶠ u in 𝓝 (f x), f (s u) = u := by
  let A := fderiv ℝ f x
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let B := LinearMap.toContinuousLinearMap L
  let k := fun u : Y => x + B u
  have hk : k 0 = x := by simp [k]
  have hd : HasFDerivAt k B 0 := B.hasFDerivAt.const_add x
  have hk' : AnalyticAt ℝ k 0 := analyticAt_const.add (B.analyticAt 0)
  let F := f ∘ k
  have h₀ : F 0 = f x := congrArg f hk
  have ha : ContDiffAt ℝ ω F 0 := (hf.comp_of_eq hk' hk).contDiffAt
  let e := ContinuousLinearEquiv.refl ℝ Y
  have he : HasFDerivAt F (e : Y →L[ℝ] Y) 0 := by
    have h : HasFDerivAt f A (k 0) := by rw [hk]; exact hf.differentiableAt.hasFDerivAt
    refine (h.comp 0 hd).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun y => LinearMap.congr_fun hL y
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let i := ha.localInverse he hn
  have hi : AnalyticAt ℝ i (F 0) := (ha.to_localInverse he hn).analyticAt
  have hi₀ : i (F 0) = 0 := (ha.hasStrictFDerivAt' he hn).eventually_left_inverse.self_of_nhds
  have hir : ∀ᶠ u in 𝓝 (F 0), F (i u) = u := (ha.hasStrictFDerivAt' he hn).eventually_right_inverse
  rw [h₀] at hi hi₀ hir
  exact ⟨k ∘ i,(congrArg k hi₀).trans hk,hk'.comp_of_eq hi hi₀,hir⟩

variable {k : ℕ} {G : X → Z} {r : X → Rows k} {x : X}

omit [FiniteDimensional ℝ Z] in
/-- Joint submersivity of G and r follows from independent transverse
coordinates and the regular auxiliary graph block. Auxiliary variations
leave all transverse coordinates fixed. -/
theorem regular_block (A : Z →L[ℝ] X)
    (hg : Surjective ((fderiv ℝ G x).comp A)) (hr : Surjective (fderiv ℝ r x))
    (h : (fderiv ℝ r x).comp A = 0) : Surjective ((fderiv ℝ G x).prod (fderiv ℝ r x)) := by
  apply onto_prod _ _ (fun z => by obtain ⟨y,hy⟩ := hg z; exact ⟨A y,hy⟩)
  intro w
  obtain ⟨u,hu⟩ := hr w
  obtain ⟨z,hz⟩ := hg (fderiv ℝ G x u)
  have he : fderiv ℝ r x (A z) = 0 := DFunLike.congr_fun h z
  refine ⟨u-A z,?_,?_⟩
  · rw [map_sub,sub_eq_zero]; exact hz.symm
  rw [map_sub,hu,he,sub_zero]

theorem rank_on_graph {L W : X → Rows k} {H : Fin (k+1) → ℝ → ℝ}
    (ha : AnalyticAt ℝ G x) (hb : AnalyticAt ℝ r x)
    (hc : AnalyticAt ℝ L x) (hw : AnalyticAt ℝ W x)
    (hg : G x = 0) (hr : r x = 0)
    (hs : Surjective ((fderiv ℝ G x).prod (fderiv ℝ r x))) (hn : ∀ i, W x i ≠ 0)
    (hh : ∀ i, AnalyticAt ℝ (H i) 0) (hz : ∀ i, H i 0 = 0) (hp : ∏ i, deriv (H i) 0 ≠ 1)
    (he : ∀ᶠ y in 𝓝 x, G y = 0 → L y = W y * mismatch H (r y)) :
    Surjective ((fderiv ℝ G x).prod (fderiv ℝ L x)) := by
  have hG := ha.differentiableAt.hasFDerivAt
  have hR := hb.differentiableAt.hasFDerivAt
  have h₀ : (G x,r x) = (0,0) := Prod.ext hg hr
  obtain ⟨f,hf,hf',hf''⟩ := local_section (ha.prod hb) (by rw [(hG.prodMk hR).fderiv]; exact hs)
  change f (G x,r x) = x at hf
  change AnalyticAt ℝ f (G x,r x) at hf'
  change (∀ᶠ z in 𝓝 (G x,r x), (G (f z),r (f z)) = z) at hf''
  rw [h₀] at hf hf' hf''
  let s := fun u : Rows k => f (0,u)
  have hs₀ : s 0 = x := hf
  have has : AnalyticAt ℝ s 0 := hf'.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hs' : ∀ᶠ u in 𝓝 (0:Rows k), G (s u) = 0 ∧ r (s u) = u :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hf'').mono
      fun _ h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have h₁ : G ∘ s =ᶠ[𝓝 0] (fun _ => 0) := hs'.mono fun _ h => h.1
  have h₂ : L ∘ s =ᶠ[𝓝 0] (fun u => W (s u) * mismatch H u) := by
    filter_upwards [hs',has.continuousAt.tendsto.eventually (hs₀.symm ▸ he)] with u hu hv
    exact (hv hu.1).trans (by rw [hu.2])
  let B := fderiv ℝ s 0
  have hd := has.differentiableAt.hasFDerivAt
  have hBG : (fderiv ℝ G x).comp B = 0 := by
    have h : HasFDerivAt G (fderiv ℝ G x) (s 0) := hs₀.symm ▸ hG
    exact (h.comp 0 hd).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h₁)
  have hBL (u : Rows k) : fderiv ℝ L x (B u) = W x * (fderiv ℝ (mismatch H) 0 u) := by
    have h : HasFDerivAt L (fderiv ℝ L x) (s 0) := by rw [hs₀]; exact hc.differentiableAt.hasFDerivAt
    have h' := ((hw.comp_of_eq has hs₀).differentiableAt.hasFDerivAt.mul
      (analytic hh).differentiableAt.hasFDerivAt)
    have heq := (h.comp 0 hd).unique (h'.congr_of_eventuallyEq h₂)
    have e := congrArg (fun M : Rows k →L[ℝ] Rows k => M u) heq
    simpa [B,zero hz,hs₀] using e
  apply onto_prod _ _ (fun z => by obtain ⟨y,hy⟩ := hs (z,0); exact ⟨y,congrArg Prod.fst hy⟩)
  intro v
  obtain ⟨u,hu⟩ := (bijective hh hp).2 (fun i => v i / W x i)
  refine ⟨B u,DFunLike.congr_fun hBG u,?_⟩
  rw [hBL,hu]
  ext i
  exact mul_div_cancel₀ _ (hn i)

end
end Hilbert16.Cyclic
