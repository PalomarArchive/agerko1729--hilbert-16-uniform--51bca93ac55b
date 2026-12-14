module

public import Hilbert16.Flags.CoverLower
public import Hilbert16.Flags.Extensible
public import Hilbert16.Insertion.AlgebraCore

@[expose] public section

/-! For fixed dependent backgrounds, the intrinsic algebra is a
differential elimination language. The power maps need not be
independent of the free inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Flags Elimination Complexify
variable {α : Type} {D : System α} {B : Box}

def StateGraph.Stationary (G : StateGraph D B) := ∃ c : Fin (D.n+1) → ℂ, G.Linked (fun i _ => c i)

theorem StateGraph.Linked.sub {G : StateGraph D B} {bg} (h : G.Linked bg) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    (G.sub σ hs).Linked bg := ⟨h.analytic,h.agrees⟩

def stationaryRules : GraphRules where
  algebra B := B.universal.full
  good := StateGraph.Stationary
  subseq G h σ hs := by
    obtain ⟨c,hc⟩ := h
    exact ⟨⟨c,hc.sub σ hs⟩,Chart.universal_sub (C := G.chart) σ hs⟩
  ordinary G h _ hg := Chart.universal_regular (C := G.chart) h.choose_spec.differential (G.W.regular_ordinary hg)
  analytic _ _ _ hf := (Box.GermRing.analytic hf).filter_mono (Box.ranges_le_nearby _)
  jet _ _ _ hf k v := Box.GermRing.jet hf k v
  normalize _ h _ hf a := h.choose_spec.universal_normalize hf a
  order G h _ hf := h.choose_spec.probe.presented_order (Box.GermRing.mem (h.choose_spec.universal_le hf))
  lower G h _ hf _ _ C := by
    obtain ⟨c,hc⟩ := h
    obtain ⟨H,he,hu,hh,hp⟩ := hc.universal_lower C hf (.of_forall fun _ _ _ => rfl)
    exact ⟨H,⟨c,hh⟩,he,hu,hp⟩

theorem stationary_differential : stationaryRules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (Box.GermRing.partials hf v)
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (hg.choose_spec.universal_inv hf hs)

theorem stationary_parameters : stationaryRules.Parameters := by
  intro α D B G hg P
  obtain ⟨c,hc⟩ := hg
  exact ⟨⟨c,P.linked G hc⟩,fun _ hf => P.universal G hf⟩

end Hilbert16.Insertion

namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

abbrev universalRing := (baseGraph C).chart.universal.full

theorem regular_universalRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ universalRing C := by
  rw [← base_weight] at h
  exact Chart.universal_regular (C := (baseGraph C).chart) (System.start C).differential h

def universalRings : Rings := ⟨@universalRing,@regular_universalRing⟩

end Hilbert16.Interior.Bridge


