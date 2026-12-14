module

public import Hilbert16.Flags.PhysicalInitial
public import Hilbert16.Flags.StrongAssign

@[expose] public section

/-! Limits and implicit selections of physical transfer representatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}
  (hp : G.Probe ξ bg τ) {F : Point D.n Y → ℂ} {g : Y → ℂ} {K : B.Scalar}

include hp
lemma Probe.germ_limit [CompleteSpace Y] (h : D.M.GermValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) :
    B.Converges K (Complex.re ∘ g ∘ ξ) := by
  obtain ⟨U,⟨J,hj,hu⟩,he',hc⟩ := h
  have hv := (he'.comp_tendsto hp.ambient).trans he
  filter_upwards [hp.local_pin,hp.analytic.eventually_analyticAt,
    hp.analytic.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr hj),
    hp.analytic.continuousAt.tendsto.eventually hc,Box.ordinary_near (hv.filter_mono B.ranges_le_nearby)]
    with y hy ha hj hc he
  have ht : Tendsto (G.pointAt ξ τ) ((B.free ×ˢ 𝓝 y).bind 𝓝) (D.M.ambient bg (ξ y)) := by
    intro s hs
    refine hy (P := fun w => D.sensed ξ w ∈ s) ?_
    exact fun z => (D.pinned_ambient (bg := bg) (z := z) ha.eventually_analyticAt
      (fun _ hx => hx.continuousAt.continuousWithinAt)).eventually hs
  have hl : B.free ×ˢ 𝓝 y ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 :=
    fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have hh := (((hu.ambient_limit hj).comp ht).mono_left hl).congr' he
  rw [hc] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

omit hp in
theorem Calculus.profile [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y] (h : G.Calculus ξ bg τ)
    (hf : D.M.StrongValue bg (ξ B.b) F g)
    (he : F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ K) : B.Limits K (Complex.re ∘ g ∘ ξ) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have ha := (Complex.reCLM.analyticAt _).comp ((hf.germ.analytic.restrictScalars (𝕜 := ℝ)).comp h.probe.analytic)
  exact (h.differentiated ((Physical.input hf).congr he)).limits ha (h.probe.germ_limit hf.germ he)

variable [CompleteSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] {b : E} {V : Point D.n (Y × E) → E} {v : Y × E → E}
  {u : B.X × B.Y → E}

theorem Probe.select (s : D.M.Solution bg (ξ B.b) b V v)
    (hu : Tendsto u B.nearby (𝓝 b))
    (hz : ∀ᶠ w in B.nearby, V (append (G.pointAt ξ τ w,u w)) = 0) :
    s.value ∘ G.pointAt ξ τ =ᶠ[B.nearby] u := by
  have ht := (D.M.ambient_append bg (ξ B.b) b).comp (hp.ambient.prodMk hu)
  filter_upwards [ht.eventually s.unique,hz] with x hx hz
  exact hx.mp hz

end Hilbert16.Insertion.StateGraph


