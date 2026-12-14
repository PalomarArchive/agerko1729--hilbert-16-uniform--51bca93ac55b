module

public import Hilbert16.Flags.PhysicalTransport

@[expose] public section

/-! A simple real center selected on a linked chart agrees on open
neighborhoods with the implicit branch of the complex transfer. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {η : A.rest.Y → X}
  {k : X → Y} {r : X × ℂ → Y} {u : A.rest.Scalar} {K : B.Scalar} {c : ℝ}

theorem Calculus.center_solve (h : G.Calculus ξ bg Prod.snd) (hp : G.Prepared ξ bg Prod.snd K c)
    (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hk : AnalyticAt ℂ k (η A.b)) (hk' : k (η A.b) = ξ B.b)
    (hr : AnalyticAt ℂ r (η A.b,A.t))
    (he : ∀ y (t : ℝ), ξ (A.read (y,t)) = r (η y,t))
    (hv : H.Probe η (fun i => bg i ∘ k) Prod.snd) :
    H.Prepared η (fun i => bg i ∘ k) Prod.snd u A.t ∧
      G.Transport H ξ bg Prod.snd η (fun i => bg i ∘ k) Prod.snd (A.plan u) := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  have : B.ranges.NeBot := B.hits.neBot
  have hc' : c = 0 := tendsto_nhds_unique ((hp.limit h.probe).mono_left B.ranges_le_nearby) hc.base
  obtain ⟨F,g,hf,hF,hg⟩ := hp
  have hr' : r (η A.b,A.t) = ξ B.b := (he _ _).symm.trans (congrArg ξ (A.read_coords _))
  let k' := k ∘ (Prod.fst : X × ℂ → X)
  have ha : AnalyticAt ℂ k' (η A.b,(A.t:ℂ)) := hk.comp_of_eq analyticAt_fst rfl
  have hu := hf.rebase ha hr hk' hr'
  change D.M.StrongValue (liftBG (fun i => bg i ∘ k) ℂ) (η A.b,A.t) _ _ at hu
  obtain ⟨_,hd⟩ := hc.profile (h.profile hf hF)
  let P := fun z : ℂ => g (r (η A.b,z))
  have hP : AnalyticAt ℂ P A.t := hu.germ.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have heP : A.profile (Complex.re ∘ g ∘ ξ) = fun t : ℝ => (P t).re := by
    funext t; exact congrArg (Complex.re ∘ g) (he _ _)
  rw [heP,hP.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
  have hn : deriv P A.t ≠ 0 := fun hz => hd (congrArg Complex.re hz)
  have hi : (fderiv ℂ P A.t).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn),by
      ext; change (1:ℂ)*deriv P A.t = _; rw [one_mul]; rfl⟩
  have hz : (g ∘ r) (η A.b,A.t) = 0 := by rw [comp_apply,hr',hg,hc']; rfl
  obtain ⟨s,hs⟩ := hu.toMap.solve hz hi
  have hrp : ∀ᶠ w in A.rest.nearby, G.pointAt ξ Prod.snd (A.plan u w) =
      Prod.map id r (append (H.pointAt η Prod.snd w,(u w:ℂ))) := by
    filter_upwards [eventually_all.mpr hw] with w hw
    exact Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (he w.2 (u w))
  have hs' : s.value ∘ H.pointAt η Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
    refine hv.select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_
    filter_upwards [hrp,hc.nearby.eventually hF,hc.zero] with w hw hF hz
    change F (Prod.map id r (append (H.pointAt η Prod.snd w,(u w:ℂ)))) = 0
    rw [← hw]
    exact hF.trans (congrArg Complex.ofReal hz)
  refine ⟨⟨_,_,hs.presented.scalar,hs',s.base⟩,?_⟩
  have he' : s.center (η A.rest.b) = (A.t:ℂ) := s.base
  refine transport_of_rebase hc.nearby hk hk' hs.presented (r := r) (he'.symm ▸ hr) (he'.symm ▸ hr') ?_
  filter_upwards [hs',hrp] with w hs hr
  rw [insertArg,show s.value (H.pointAt η Prod.snd w) = (u w:ℂ) from hs]
  exact hr

end Hilbert16.Insertion.StateGraph

