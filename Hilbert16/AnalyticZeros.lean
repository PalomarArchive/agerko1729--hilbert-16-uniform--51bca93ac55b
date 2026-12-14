module

public import Hilbert16.LocalZeros
public import Hilbert16.WeierstrassPoly
public import Hilbert16.Weierstrass

@[expose] public section

/-!
# Isolated real analytic zeros in finite dimension

Choose a regular direction and use Weierstrass preparation. A real
root persists on at least one of finitely many coefficient strata.
An isolated zero therefore projects to an isolated zero of the
corresponding stratum equation. This decreases the ambient dimension.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def polynomialLift {m : ℕ} (c : E → Fin m → ℝ) (z : E × ℝ) : ℝ :=
  z.2 ^ m + ∑ i : Fin m, c z.1 i * z.2 ^ i.val

omit [FiniteDimensional ℝ E] in
private theorem finiteNear_monic {m : ℕ} {c : E → Fin m → ℝ} {a : E}
    (hc : AnalyticAt ℝ c a)
    (hind : ∀ f : E → ℝ, AnalyticAt ℝ f a → FiniteNear (isolatedZeros f) a) :
    FiniteNear (isolatedZeros (polynomialLift c)) (a,0) := by
  obtain ⟨n,g,hg,hp⟩ := monic_root_survival m
  have hx (x : E) (t : ℝ) (hcont : ContinuousAt c x)
      (hi : (x,t) ∈ isolatedZeros (polynomialLift c)) :
      ∃ i, x ∈ isolatedZeros (g i ∘ c) := by
    obtain ⟨U,hu,V,hv,hUV⟩ := mem_nhds_prod_iff.mp hi.2
    obtain ⟨i,h₀,hs⟩ := hp (c x) t hi.1
    refine ⟨i,h₀,?_⟩
    filter_upwards [hu, hcont.tendsto.eventually (hs V hv)] with y hy hy' he
    obtain ⟨s,hs',hys⟩ := hy' he
    have heq : (y,s) = (x,t) := hUV ⟨hy,hs'⟩ hys
    exact congrArg Prod.fst heq
  choose S hS hs using (show ∀ i, FiniteNear (isolatedZeros (g i ∘ c)) a from
    fun i => hind _ ((hg i _).comp hc))
  let K := ⋃ i, S i
  have hK : K.Finite := finite_iUnion hS
  let T := fun x : E => {t : ℝ | polynomialLift c (x,t) = 0}
  have hT (x : E) : (T x).Finite := finite_monic_roots (c x)
  refine ⟨⋃ x ∈ K, {x} ×ˢ T x, hK.biUnion (fun x _ => (finite_singleton x).prod (hT x)), ?_⟩
  have he : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ isolatedZeros (g i ∘ c) → x ∈ S i :=
    eventually_all.mpr hs
  have hf : Tendsto (Prod.fst : E × ℝ → E) (𝓝 (a,0)) (𝓝 a) := continuous_fst.continuousAt
  filter_upwards [hf.eventually he, hf.eventually hc.eventually_analyticAt] with z hz hz' h0
  obtain ⟨i,hi⟩ := hx z.1 z.2 hz'.continuousAt h0
  exact mem_iUnion₂.mpr ⟨z.1, mem_iUnion_of_mem i (hz i hi), rfl, h0.1⟩

private theorem finiteNear_succ {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hind : ∀ g : E → ℝ, AnalyticAt ℝ g 0 → FiniteNear (isolatedZeros g) 0) :
    FiniteNear (isolatedZeros f) 0 := by
  by_cases hz : f =ᶠ[𝓝 0] 0
  · exact finiteNear_zero f hz
  obtain ⟨e,he⟩ := WeierstrassCoordinates.vertical_germ hf hz
  have ha : AnalyticAt ℝ (f ∘ e) (0,0) :=
    hf.comp_of_eq (e.toContinuousLinearMap.analyticAt _) e.map_zero
  obtain ⟨m,c,u,hc,_,hu,hu',heq⟩ := exists_weierstrass ha he
  have he' : ∀ᶠ z in 𝓝 ((0,0) : E × ℝ), (f ∘ e) z = 0 ↔ polynomialLift c z = 0 := by
    filter_upwards [heq, hu.continuousAt.eventually_ne hu'] with z hz hn
    rw [hz, mul_eq_zero, or_iff_left hn]
    rfl
  have H := finiteNear_of_homeo e.toHomeomorph f 0
    (finiteNear_of_germ he' (finiteNear_monic hc hind))
  change FiniteNear _ (e 0) at H
  rwa [map_zero] at H

theorem analytic_scalar_finiteNear {f : E → ℝ} {a : E} (hf : AnalyticAt ℝ f a) :
    FiniteNear (isolatedZeros f) a := by
  generalize hn : Module.finrank ℝ E = n
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact ⟨{a}, finite_singleton _, .of_forall fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, hn]
      simp)
    let v := e.toHomeomorph.trans (Homeomorph.addLeft a)
    have he : v 0 = a := by change a + e 0 = a; simp
    have ha : AnalyticAt ℝ v 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
    have hg := finiteNear_succ (hf.comp_of_eq ha he) (fun _ hp => ih hp (by simp))
    exact he ▸ finiteNear_of_homeo v f 0 hg

theorem analytic_finiteNear {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) :
    FiniteNear (isolatedZeros f) a := by
  have he : ∀ᶠ z in 𝓝 a, f z = 0 ↔ Domain.quad (f z) = 0 := by
    filter_upwards [] with z
    simp [Domain.quad]
  exact finiteNear_of_germ he (analytic_scalar_finiteNear ((Domain.analytic_quad _).comp hf))

end Hilbert16
