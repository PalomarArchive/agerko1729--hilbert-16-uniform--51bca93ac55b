module

public import Hilbert16.Flags.ShiftBackground

@[expose] public section

/-! Pullback to a regular scalar center when one dependent
logarithm records the eliminated coordinate. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B : Box} {R : B.GermRing}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : B.X × B.Y → E} {b : E} {u : B.Scalar} {c : ℝ}

theorem Operates.pair (h : R.Operates) (hf : ∀ p : E →L[ℝ] ℝ, p ∘ F ∈ R.ring)
    (hu : u ∈ R.ring) (ht : Tendsto F B.nearby (𝓝 b)) (hv : Tendsto u B.nearby (𝓝 c))
    {s : E × ℝ → ℝ} (hs : AnalyticAt ℝ s (b,c)) : (fun w => s (F w,u w)) ∈ R.ring := by
  refine Operates.apply h (fun p => ?_) (ht.prodMk_nhds hv) hs
  have h₁ := hf (p.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have h₂ := R.ring.mul_mem hu (R.constants (p (0,1)))
  refine R.germ (R.ring.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p (F w,0) + u w • p (0,1) = p (F w,u w)
  rw [← map_smul,← map_add]
  simp

end Hilbert16.Elimination.Box.GermRing

namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Complexify Box.GermRing
variable {α β : Type} {D : System α} {T : System β} {B E : Box} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest} {I : StateGraph T E}
  {bg : Fin (T.n+1) → ComplexSpace E.Y → ℂ}
  {g : E.X × E.Y → A.rest.X × A.rest.Y} {u : A.rest.Scalar} {K : B.Scalar}

def alignedSlide (h : A.RootGraph K u) (hw : A.Aligned G.W H.W u) (hi : I.Linked bg)
    (P : H.chart.Slide I bg g) (hv : u ∘ g ∈ (I.presented bg).ring) :
    G.chart.Slide I bg (A.plan u ∘ g) where
  ambient := h.nearby.comp P.ambient
  goes := A.put_limit.comp ((P.goes).prodMk (h.limit.comp P.goes))
  index := P.index
  inc := P.inc
  dep i ht := P.dep i ((H.positive_iff _).mpr ((G.positive_iff _).mp ht))
  offset i := (I.presented bg).germ (P.offset i) (((hw i.rev).symm.comp_tendsto P.ambient).sub .rfl)
  small i := (P.small i).congr' (((hw i.rev).symm.comp_tendsto P.ambient).sub .rfl)
  ordinary p := Operates.pair hi.probe.operates P.ordinary hv P.ord_limit (h.near_limit.comp P.ambient)
    (s := p ∘ A.read) ((p.analyticAt _).comp (analyticAt_const.add (A.e.analyticAt _)))

def ReadAxis (G : StateGraph D B) (A : B.Axis) :=
  ∃ i, D.M.dep i ∧ ∃ k : A.E × ℝ → ℝ, AnalyticAt ℝ k (A.b,D.bg i G.c) ∧
    ∀ᶠ w in B.nearby, k ((A.coords w.2).1,D.bg i (G.state w)) = (A.coords w.2).2

theorem ReadAxis.root (ha : G.ReadAxis A) (h : A.RootGraph K u)
    (he : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) (hi : I.Linked bg)
    (P : H.chart.Slide I bg g) : u ∘ g ∈ (I.presented bg).ring := by
  obtain ⟨i,hd,k,hk,hv⟩ := ha
  have hf := hi.background_read P hd
  have ht := ((D.bg_analytic i _).continuousAt.tendsto.comp
    (Box.tendsto_nearby G.target (G.analytic.mono fun _ hx => hx.continuousAt))).comp (h.nearby.comp P.ambient)
  have hw := ((he.symm.comp_tendsto P.ambient).fun_comp (D.bg i ∘ Prod.snd))
  have hs := Operates.pair hi.probe.operates P.ordinary hf P.ord_limit (ht.congr' hw) hk
  refine (I.presented bg).germ hs ?_
  filter_upwards [(h.nearby.comp P.ambient).eventually hv,hw] with w hv hw
  have hc : A.coords (A.plan u (g w)).2 = ((g w).2,u (g w)) := by
    simp [Box.Axis.coords,Box.Axis.plan,Box.Axis.put,Box.Axis.read]
  change D.bg i (G.state (A.plan u (g w))) = D.bg i (H.state (g w)) at hw
  simp only [comp_apply,hc,hw] at hv
  exact hv

theorem ReadAxis.pull (ha : G.ReadAxis A) (h : A.RootGraph K u)
    (he : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) (hK : K ∈ G.chart.mobile.full)
    {f : B.Scalar} (hf : f ∈ G.chart.mobile.full) : f ∘ A.plan u ∈ H.chart.mobile.full := by
  refine Box.GermRing.pull G.chart.mobile_operations hK h ?_ hf
  intro f hf β T E I bg hi g P
  exact (mem hf) hi (alignedSlide h (fun i => he.symm.fun_comp (D.W.Z i)) hi P (ha.root h he hi P))

end Hilbert16.Insertion.StateGraph


