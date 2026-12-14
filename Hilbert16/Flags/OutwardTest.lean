module

public import Hilbert16.Flags.OutwardSamples
public import Hilbert16.Flags.OutwardEstimate

@[expose] public section

/-! The geometric flanks of a deck and of its fixed-path
tests lie in the common outer collection. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => TracePoint n (ι → ℂ) H
attribute [local irreducible] sampleBorder
open Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "Φ" => Traced i (ι→ℂ) (α × ℂ)


namespace TestPath.FixedSet
variable {P : TestPath.FixedSet L bg y} (h : P ∈ E)
include h
lemma outward (hp : P.T.moving.SidePhase P.phases) (hw : P.OwnPhase) :
    P.T.moving.OutwardTest (mixed S E) P.phases P.inputs := by
  refine ⟨P.hv,hw,fun i => ⟨fun x => (P.a,x.2),?_⟩⟩
  exact enters (L:=L) (bg:=bg) (y:=y) (show P.trace i hp hw ∈ samples S E i from .inr ⟨P,h,hp,hw,rfl⟩)
end TestPath.FixedSet

namespace Deck
variable {D : L.Deck m ι} {d k : ℕ} {ε R₀ q' : ℝ} {T : L.Roaming m A R₀ U q' 0}
  (h : D.At bg ε T) (hR : R₀ ≤ B) (V : D.Data bg y M A B p d k)
  (hu : U < p) (G : D.Bounds bg y A B p U ε d) (K : D.Charges bg A B p ε)
  (base : β × ℂ → Point n (ι→ℂ))

def Data.packet : SampleSet L bg y := ⟨β,m,D,A,B,p,M,d,k,V,base⟩
variable [l.NeBot] [m.NeBot]
include h hR V hu G K
theorem Bounds.outward (hs : V.packet base ∈ S) : T.OutwardTest (mixed S E) (D.phase bg ε) (D.route bg ε base) := by
  refine ⟨fun _ => G.trial h hR V hu,fun _ => .rfl,fun i => ?_⟩
  obtain ⟨he,hb,ha,hz⟩ := G.actual_pair h hR V base (i:=i) (.inr rfl)
  let P := V.packet base
  let s := T.flank i 0
  have ht : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop :=
    ((G.phases h hR V hu K).2.1.large i 0).congr' (hz.fun_comp re)
  let t := P.trace i s ht
  have hm : t ∈ samples S E i := .inl ⟨P,hs,s,ht,he,rfl⟩
  refine ⟨fun x => (D.a x.1,x.2),(enters (L:=L) (bg:=bg) (y:=y) hm).congr' ?_⟩
  filter_upwards [hb,ha] with x hb ha
  rw [hb,ha]
  rfl

end Deck
end Hilbert16.Flags.Layout


