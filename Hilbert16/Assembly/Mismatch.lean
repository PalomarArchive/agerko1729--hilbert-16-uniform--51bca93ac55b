module

public import Hilbert16.Assembly.Regular

@[expose] public section

/-!
# Rank and separation of assembled words (§13.9)

At a target, choose one flow box for each endpoint variable.
The physical links give an oriented holonomy chain. Each
reduced equation is a nonzero analytic multiple of its
holonomy mismatch, including away from the transfer zero set.
-/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Holonomy
open scoped Topology

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {k : ℕ} {p : P} {V : Plane → Plane} {C : Set Plane} {x : Vars k Z}
  {L : I k → Rule P Z}

theorem mismatch (ha : AnalyticOnNhd ℝ V univ) (hc : IsHyperbolicOrbit V C)
    (ht : target L p V C x) :
    Nonempty (CyclicMismatch ((system L).eqn p) (endpoint 0) C x) := by
  let ρ := finRotate (k+1)
  let h := fun i => Classical.choice (ht.2 i)
  have hn (i) : V (x.1 i) ≠ 0 := hc.1.ne_zero ha.contDiff (ht.1 i)
  let B : Boxes V x := fun i => Classical.choice (box ha (hn i))
  let u : ∀ i, Link (B i) (B (ρ i)) (h i).U := fun i =>
    Classical.choice (link _ _ ha (hn (ρ i)) (h i).open_U (h i).passage)
  let H := fun i => (u i).H
  have hH (i) : AnalyticAt ℝ (H i) 0 := (u i).analytic
  have h₀ (i) : H i 0 = 0 := (u i).zero
  let chain : Chain V C H :=
    { σ := fun i => sectionAt V (x.1 i)
      ψ := fun i => (u i).ψ
      τ := fun i => (u i).τ
      cut := fun i => by rw [section_zero]; exact ht.1 i
      regular := fun i => (sectionD _ _).differentiableAt
      transverse := fun i => by rw [(sectionD _ _).deriv,section_zero]; exact (Rotation.det_J_pos (hn i)).ne'
      analytic := hH
      fixes := h₀
      link := fun i => (u i).travels }
  choose w hw hn' he using fun i => (u i).factor (h i).analytic (h i).nonzero (h i).vanishes
  let W := fun y : Vars k Z => fun i => w i (port i y).1
  let split := (flatten k Z).prodCongr (ContinuousLinearEquiv.refl ℝ (Cyclic.Rows k))
  have hai (i) : AnalyticAt ℝ (fun y : Vars k Z => (port i y).1) x :=
    analyticAt_fst.comp ((port i).analyticAt x)
  refine ⟨⟨k,Module.finrank ℝ (I k → Z),split,transverse B,W,H,analytic_transverse B,
    funext (fun i => (B i).ξ₀),analyticAt_pi_iff.mpr (fun i => (hw i).comp_of_eq (hai i) rfl),
    hn',hH,h₀,chain.multiplier ha hc,independent ht B,?_,?_⟩⟩
  · have hlocal (i) : ∀ᶠ y in 𝓝 x, ((L i).eqn p (port i y)).1 = 0 →
        ((L i).eqn p (port i y)).2 = w i (port i y).1 * (u i).residual (port i y).1 := by
      filter_upwards [((port i).continuous.tendsto x).eventually (h i).reduced,
        (hai i).continuousAt.tendsto.eventually (he i)] with y hred hm hg
      exact (hred hg).trans hm
    filter_upwards [eventually_all.mpr hlocal] with y hy hg
    have hzero : graph L p y = 0 := (flatten k Z).map_eq_zero_iff.mp hg
    exact funext fun i => hy i (congrFun hzero i)
  filter_upwards [((endpoint (Z := Z) (0 : I k)).continuous.tendsto x).eventually
    ((B 0).plaque ha hc.1 (ht.1 0))] with y hy hz
  exact hy (congrFun hz 0)

theorem word_mismatch [FiniteDimensional ℝ P] (L : I k → Rule P Z) (param : Poly → Poly → P)
    (A B : Poly) : (word L param).HasMismatch A B := by
  refine ⟨endpoint (Z := Z) (0 : I k),fun x _ => (endpoint (Z := Z) (0 : I k)).analyticAt x,?_⟩
  exact fun C hC x _ ht => mismatch (analytic_field A B) hC.1 ht

end
end Hilbert16.Assembly
