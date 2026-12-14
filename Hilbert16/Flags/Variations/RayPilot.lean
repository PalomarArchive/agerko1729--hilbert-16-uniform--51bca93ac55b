module

public import Hilbert16.Flags.Variations.RayInput
public import Hilbert16.Flags.Variations.Costs
public import Hilbert16.Flags.ActiveScales
public import Hilbert16.Flags.Sampling

@[expose] public section

/-! Free-scale hypotheses for recentering a row follow from the
sampled targets. Only a one-sided height comparison is needed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
local notation "X" => Point n (ι → ℂ)
local notation "M" => H.masks

open Complexify
variable {A B D p δ : ℝ} {d : ℕ} {u : ι → ℝ}
    {Q : L.TargetFamily m B (Y := ι → ℂ)} {e : Filter κ}
    {G : Site L i z Q.place e}
    [l.NeBot] (hc : L.FreezeContext D u bg) (hA : D ≤ A) (hp : 2 ≤ p) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hq : Q.Sampling bg u d) (he : e ≤ Q.part A p i δ)
include hc hA hp hd hq he

theorem RayPilot.of_sampling (hv : CostsAtMost e (overhead i Q.point Q.place) G.masks.V)
    (ha : ∀ᶠ x in e,AnalyticAt ℂ (g x) (Q.place x)) (hh : ∀ N,ExpJets e G.masks.V N g Q.place) :
    RayPilot G Q.anchor g := by
  obtain ⟨q,C,ht,h⟩ := hq
  obtain ⟨K,_⟩ := active_site hc.analytic hc.symm hc.fixed hA h ht hp i hd
  refine ⟨(h.active_free ht hc.analytic hc.symm hc.fixed hA hp hd).filter_mono he,?_,ha,hh⟩
  intro j hj hf N
  have ha := h.active_scales ht hc.analytic hc.symm hc.fixed hA hp hd hj hf N
  refine ⟨ha.regular.filter_mono he,fun k hk => hv.growth (K.large.mono_left he) ?_⟩
  obtain ⟨B,hb⟩ := ha.size k hk
  exact ⟨B,hb.filter_mono he⟩

theorem RayPilot.of_close (hb : ∀ᶠ x in e,((Q.point x).1 i).re ≤ ((z x).1 i).re+1)
    (ha : ∀ᶠ x in e,AnalyticAt ℂ (g x) (Q.place x)) (hh : ∀ N,ExpJets e G.masks.V N g Q.place) :
    RayPilot G Q.anchor g := by
  refine RayPilot.of_sampling hc hA hp hd hq he (CostsAtMost.of_close G.large (b:=1) ?_) ha hh
  filter_upwards [hb] with x hx
  change 1+((Q.point x).1 i).re+costHeight i (Q.place x) ≤ 1+((z x).1 i).re+costHeight i (Q.place x)+1
  linarith

omit hc hA hp hd hq he [l.NeBot] in
theorem RayPilot.source (hg : RayPilot H a g) (h : Active H bg y)
    (hb : Tendsto (fun x => seed x (t x)) m (𝓝 y))
    (hd : ∀ᶠ x in m,ContinuousAt (seed x) (t x)) :
    ∀ᶠ x in m,ContinuousAt (rayInput L bg i (a x) (seed x)) (t x) := by
  have hz : ∀ᶠ u in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (h.analytic j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  filter_upwards [hb.eventually hz,hd,hg.free] with x hb hd hf
  exact (L.joint_lower bg hb hf).continuousAt.comp_of_eq (continuousAt_id.prodMk hd) rfl

end Hilbert16.Flags.Layout.Profile



