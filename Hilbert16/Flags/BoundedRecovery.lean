module

public import Hilbert16.Flags.CoreProbe
public import Hilbert16.Flags.TotallyReal

@[expose] public section

/-! Boundedness on the real chart excludes strictly negative leaves
on a full complex ordinary neighborhood. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {τ : B.X × B.Y → B.Y} {f : B.Scalar}
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {J : Set (ComplexSpace B.Y)}
  (p : G.Probe (incline B.Y) bg τ)
include p

theorem Probe.negative_vanish (hj : J ∈ 𝓝 (incline B.Y B.b)) (hc : IsPreconnected J)
    (hu : D.M.Certified bg J U le_rfl)
    (he : U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hb : B.BoundedValues f) : U.Cleared J 0 := by
  by_cases hz : U.Null J
  · exact hz.cleared 0
  let K := incline B.Y ⁻¹' J
  have hk : K ∈ 𝓝 B.b := (incline B.Y).continuous.continuousAt.tendsto hj
  have hl : incline B.Y '' K ⊆ J := image_preimage_subset _ _
  have he' (v) (g : Bool → ComplexSpace B.Y → ℂ) (d) (hg : Tree.Lead J U v g d)
      (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) J) : EqOn (g false) (g true) J := by
    have ht := p.diagonal_near hk (incline B.Y).continuous.continuousOn (hu.restrict hl)
      (hg.restrict hl) (fun σ => (ha σ).mono hl)
    have h₀ : (g false - g true) ∘ incline B.Y =ᶠ[𝓝 B.b] 0 :=
      ht.mono fun _ h => sub_eq_zero.mpr h
    have hd : AnalyticOnNhd ℂ (g false - g true) J := (ha false).sub (ha true)
    have hy := mem_of_mem_nhds hj
    exact fun _ hx => sub_eq_zero.mp
      (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hy (uniqueness (hd _ hy) h₀) hx)
  obtain ⟨v,g,d,hg,ha,u,hu',hn⟩ := hu.legal.first hz he'
  have hc' := hg.cleared.mono hl
  obtain ⟨d',hd'⟩ := hc'.first
  rw [hg.at_order] at hd'
  have ht := p.normalized hk (incline B.Y).continuous.continuousOn (hu.restrict hl) he hd' (ha.mono hl)
  let c := fun y => (g (incline B.Y y)).re
  have h₀ := ha _ (mem_of_mem_nhds hj)
  have hne : ¬ c =ᶠ[𝓝 B.b] 0 := by
    intro he
    have h : g ∘ incline B.Y =ᶠ[𝓝 B.b] 0 := (he.and ht).mono fun _ h => Complex.ext h.1 h.2.1
    exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (mem_of_mem_nhds hj) (uniqueness h₀ h) hu')
  have hac : AnalyticAt ℝ c B.b := (Complex.reCLM.analyticAt _).comp
    ((h₀.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hv : B.Converges (G.W.normalize v f) c := by
    filter_upwards [ht] with y ht
    exact ht.2.mono_left (fun _ hj => (eventually_bind.mp hj).mono fun _ hx => hx.self_of_nhds)
  let H : G.W.First f := ⟨v,c,hac,hne,hv⟩
  exact hg.cleared.lower (H.nonneg hb)

theorem Probe.bounded_core (hf : f ∈ G.physical (incline B.Y) bg τ) (hb : B.BoundedValues f) :
    ∃ U : Tree D.n (ComplexSpace B.Y) (D.n+1), ∃ J ∈ 𝓝 (incline B.Y B.b),
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ A in atTop, D.M.OuterAll A bg J U.root) ∧ U.Cleared J 0 ∧
      D.M.CoreValue bg (incline B.Y B.b) U.root U.centerValue ∧
      U.root ∘ G.pointAt (incline B.Y) τ =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,hu,ha,he⟩ := p.realizes_outer hf
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have ht := hu.restrict hj
  have ho : ∀ᶠ A in atTop,D.M.OuterAll A bg (Metric.ball (incline B.Y B.b) r) U.root := ha.mono fun _ h => h.restrict hj
  have hv := p.negative_vanish hk (convex_ball _ _).isPreconnected ht he hb
  refine ⟨U,_,hk,ht,ho,hv,?_,he⟩
  have h₀ : powerFn (Y := ComplexSpace B.Y) (0 : Exponent (D.n+1)) = 1 := map_one _
  simpa only [h₀,div_one,Tree.center_array] using ht.coreValue hv hk ho

end Hilbert16.Insertion.StateGraph
