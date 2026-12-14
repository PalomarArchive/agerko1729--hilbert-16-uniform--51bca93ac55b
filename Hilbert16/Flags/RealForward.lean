module

public import Hilbert16.Flags.PivotLine

@[expose] public section

/-! Reality at the incoming real anchors propagates along
the entire forward ray by analytic continuation. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} (y : ι → ℝ)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (F : Point n (ι → ℂ) → ℂ)

def incoming := ∀ᶠ p in l ×ˢ 𝓝 y,∀ᶠ u : ℝ in 𝓝 0,(F (L.jointPoint bg p.1 (u,lift p.2))).im = 0

def forwardCenters (B : ℝ) : L.ArcCenters ((l ×ˢ 𝓝 y) ×ˢ 𝓟 (Ici (-B))) B y where
  a p := p.1.1
  far := tendsto_fst.comp tendsto_fst
  u := Prod.snd
  lower := tendsto_snd.eventually (mem_principal_self _)
  val p := p.1.2
  near := tendsto_snd.comp tendsto_fst

variable {L y bg F} [l.NeBot] {c : ℂ} {w : ι → ℂ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) (hi : L.incoming y bg F)
include hg hs hp hi

theorem incoming.ray (hB : 0 ≤ B) :
    ∀ᶠ p in l ×ˢ 𝓝 y,∀ u : ℝ,-B ≤ u → (F (L.jointPoint bg p.1 (u,lift p.2))).im = 0 := by
  have hu := (L.forwardCenters y B).regular hg hs hp
  obtain ⟨S,hS,V,hV,hu⟩ := mem_prod_iff.mp hu
  filter_upwards [hS,hi] with p hS hi
  let H := fun u : ℝ => (F (L.jointPoint bg p.1 (u,lift p.2))).im
  have ha : AnalyticOnNhd ℝ H (Ici (-B)) := by
    intro u hh
    have hw := (hu (show (p,u) ∈ S ×ˢ V from ⟨hS,hV hh⟩)).1
    exact (imCLM.analyticAt _).comp ((hw.restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((ofRealCLM.analyticAt _).prod analyticAt_const) rfl)
  exact fun _ hu => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici (neg_nonpos.mpr hB) hi hu

theorem ArcCenters.arrives (P : L.ArcCenters m B y) : P.RealField bg F := by
  have hh := hi.ray hg hs hp (B := |B|+1) (by positivity)
  obtain ⟨S,hS,V,hV,hh⟩ := mem_prod_iff.mp hh
  filter_upwards [P.far.eventually hS,P.near.eventually (eventually_eventually_nhds.mpr hV),P.lower] with x hs hv hl
  have he : -(|B|+1) < P.u x := by linarith [le_abs_self B]
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds he),continuous_snd.continuousAt.eventually hv]
    with z h₁ h₂
  exact hh (show (P.a x,z.2) ∈ S ×ˢ V from ⟨hs,h₂⟩) z.1 h₁.le

end Hilbert16.Flags.Layout


