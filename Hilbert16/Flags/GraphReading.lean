module

public import Hilbert16.Flags.PinnedTest

@[expose] public section

/-! Transfer readings on saturated graphs with linked backgrounds.
The ordinary probes may drift, provided their limit at each target
is that target. No convergence of the state at other targets is required. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {Y : Type} {T : Tree n Y q} {v : Flags.Exponent q} {F : Bool → Y → ℂ}
  {d : ℕ} {O K : Set Y}

lemma Lead.restrict (h : Lead O T v F d) (hk : K ⊆ O) : Lead K T v F d := by
  induction h with
  | pair => exact .pair _
  | step h _ ih => exact .step (fun t ht w y hy => h t ht w y (hk hy)) ih

end Hilbert16.Transfer.Tree

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {ξ : X → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → X}

def observe (τ : B.X × B.Y → X) (p : B.X × B.Y) := (G.push p,τ p)
def pointAt (ξ : X → Y) (τ : B.X × B.Y → X) := D.sensed ξ ∘ G.observe τ

theorem pin_transfer [TopologicalSpace X] {y : B.Y} {x : X} {P : Space D.f × X → Prop}
    (ht : Tendsto τ ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 x))
    (hc : ∀ᶠ w in B.free ×ˢ 𝓝 y, ContinuousAt G.push w)
    (he : ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, D.linked ξ bg (G.observe τ w))
    (hp : ∀ z, ∀ᶠ w in D.pinned ξ bg z x, P w) :
    ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, P (G.observe τ w) := by
  rw [eventually_bind,eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  intro u hu
  obtain ⟨K,hK,hk⟩ := G.bounded y
  obtain ⟨z,_,hz⟩ := hK.ultrafilter_le_nhds' (u.map G.state) (hk.filter_mono hu)
  let l := (u : Filter (B.X × B.Y)).bind 𝓝
  have hl : l ≤ (B.free ×ˢ 𝓝 y).bind 𝓝 := fun _ h => eventually_bind.mpr ((eventually_bind.mp h).filter_mono hu)
  have hv : Tendsto G.push (u : Filter (B.X × B.Y)) (D.box.free ×ˢ 𝓝 z) :=
    (G.inputs.comp (tendsto_fst.mono_left hu)).prodMk hz
  have hv' : Tendsto G.push l ((D.box.free ×ˢ 𝓝 z).bind 𝓝) := by
    intro s hs
    change ∀ᶠ p in (u : Filter (B.X × B.Y)).bind 𝓝, G.push p ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [hv.eventually (eventually_bind.mp hs),hc.filter_mono hu] with p hp hc
    exact hc.eventually hp
  have hm : Tendsto (G.observe τ) l (D.pinned ξ bg z x) :=
    le_inf (hv'.prodMk (ht.mono_left hl)) (le_principal_iff.mpr (he.filter_mono hl))
  exact le_principal_iff.mpr (eventually_bind.mp (hm.eventually (hp z)))

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {ξ : B.Y → Y} {τ : B.X × B.Y → B.Y}

structure Probe (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y) : Prop where
  analytic : AnalyticAt ℝ ξ B.b
  limit : ∀ᶠ y in 𝓝 B.b, Tendsto τ ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 y)
  linked : ∀ᶠ w in B.nearby, D.linked ξ bg (G.observe τ w)

variable {G} (h : G.Probe ξ bg τ)
include h

omit [NormedSpace ℂ Y] in
lemma Probe.local_pin : ∀ᶠ y in 𝓝 B.b, ∀ {P : Space D.f × B.Y → Prop},
    (∀ z, ∀ᶠ w in D.pinned ξ bg z y, P w) → ∀ᶠ w in (B.free ×ˢ 𝓝 y).bind 𝓝, P (G.observe τ w) := by
  filter_upwards [h.limit,Box.ordinary_near G.smooth,Box.ordinary_near (eventually_bind.mp h.linked)] with y ht hc he
  exact fun hp => G.pin_transfer ht (hc.mono fun _ h => h.continuousAt) (eventually_bind.mpr he) hp

theorem Probe.ambient [CompleteSpace Y] :
    Tendsto (G.pointAt ξ τ) B.nearby (D.M.ambient bg (ξ B.b)) := by
  intro s hs
  have hj := h.analytic.eventually_analyticAt
  have hh (z) := D.pinned_ambient (bg := bg) (z := z) hj
    (show ContinuousOn ξ {y | AnalyticAt ℝ ξ y} from fun _ h => h.continuousAt.continuousWithinAt)
  exact h.local_pin.self_of_nhds (fun z => (hh z).eventually hs)

variable {J : Set B.Y} {U : Tree D.n Y (D.n+1)} {f : B.Scalar}
  (hj : J ∈ 𝓝 B.b) (hc : ContinuousOn ξ J) (hd : D.M.Certified bg (ξ '' J) U le_rfl)
  (hv : ∀ᶠ w in B.nearby, U.root (G.pointAt ξ τ w) = f w)
include hj hc hd hv

omit hv in
theorem Probe.diagonal_near 
    {v : Exponent (D.n+1)} {g : Bool → Y → ℂ} {d : ℕ}
    (hf : Tree.Lead (ξ '' J) U v g d) (ha : ∀ σ,AnalyticOnNhd ℂ (g σ) (ξ '' J)) :
    g false ∘ ξ =ᶠ[𝓝 B.b] g true ∘ ξ := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin] with y hj hp
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  have he : ∀ᶠ _ in k, g false (ξ y) = g true (ξ y) :=
    hp (fun z => D.pinned_diagonal (z := z) hj hc hd hf
      (fun σ => (ha σ _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt))
  exact he.exists.choose_spec

theorem Probe.null_local (hh : ∀ᶠ A in atTop, D.M.HoloAll A bg (ξ '' J) U.root) (hn : U.Null (ξ '' J)) :
    f =ᶠ[B.nearby] 0 := by
  have he := h.local_pin.self_of_nhds (fun z => D.pinned_null (z := z) hj hc hd hh hn)
  filter_upwards [hv,he] with p hp he
  exact Complex.ofReal_eq_zero.mp (hp.symm.trans he)

theorem Probe.normalized {v : Exponent (D.n+1)} {g : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) U v g d) (ha : AnalyticOnNhd ℂ g (ξ '' J)) :
    ∀ᶠ y in 𝓝 B.b, (g (ξ y)).im = 0 ∧
      Tendsto (G.W.normalize v f) ((B.free ×ˢ 𝓝 y).bind 𝓝) (𝓝 (g (ξ y)).re) := by
  filter_upwards [eventually_eventually_nhds.mpr hj,h.local_pin,Box.ordinary_near (eventually_bind.mp hv)] with y hj hp he
  let k := (B.free ×ˢ 𝓝 y).bind 𝓝
  have ht : Tendsto (fun w => U.root (G.pointAt ξ τ w) / G.W.monomial v w) k (𝓝 (g (ξ y))) := by
    rw [G.mono]
    intro s hs
    exact hp (fun z => (D.pinned_first (z := z) hj hc hd hf
      (ha _ (mem_image_of_mem _ (mem_of_mem_nhds hj))).continuousAt).eventually hs)
  have hu : Tendsto (fun w => (G.W.normalize v f w : ℂ)) k (𝓝 (g (ξ y))) := by
    refine ht.congr' ?_
    filter_upwards [eventually_bind.mpr he] with w hw
    rw [hw,Scales.normalize,Pi.div_apply,Complex.ofReal_div]
  have hl : B.free ×ˢ 𝓝 y ≤ k := fun _ h => (eventually_bind.mp h).mono fun _ hx => hx.self_of_nhds
  have : k.NeBot := ((B.hx.prodMk (tendsto_const_nhds (x := y))).mono_right hl).neBot
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu) tendsto_const_nhds,
    Complex.continuous_re.continuousAt.tendsto.comp hu⟩

end Hilbert16.Insertion.StateGraph
