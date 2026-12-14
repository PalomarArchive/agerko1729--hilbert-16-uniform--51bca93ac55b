module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.ArcContact
public import Hilbert16.Flags.Intrinsic.Quiet

@[expose] public section

/-! Preservation of seam jets by an implicit pivot. The only
Taylor estimates on the upper graph use independent paths
holding the trial parameter fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify ImplicitJet DiscEstimate
variable {β ι : Type} [Fintype ι] {m : Filter β} {B : ℝ} {y : ι → ℝ}
  {g : β → ℂ → ι → ℂ}

def realPlace (x : β × ℂ) : ℂ := x.2.re

theorem SeamJets.of_quiet
    (hr : ∀ᶠ x in late m B,∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (g x.1 t)) = g x.1 t)
    (h : ∀ i,Quiet (late m B) realPlace (fun x t => g x.1 t i) (y i)) :
    SeamJets m B y g := by
  have ha : ∀ᶠ x in late m B,AnalyticAt ℂ (g x.1) x.2.re :=
    (eventually_all.mpr fun i => (h i).hol).mono fun _ hx => AnalyticAt.pi hx
  refine ⟨ha.and hr,tendsto_pi_nhds.mpr (fun i => (h i).limit),?_⟩
  intro k hk
  refine tendsto_pi_nhds.mpr fun i => ((h i).positive k hk).congr' ?_
  exact ha.mono fun _ hx => project_jet hx i k

variable {u : β → ℂ → ℂ} {f : β → V → ℂ} {p : ι → β → V → ℂ} {c d : ℂ}
local notation "T" => late m B

theorem SeamJets.implicit
    (hu : ∀ᶠ x in T,AnalyticAt ℂ (u x.1) (realPlace x))
    (hl : Tendsto (fun x => u x.1 (realPlace x)) T (𝓝 c))
    (hz : ∀ᶠ x in T,read (f x.1) (u x.1) =ᶠ[𝓝 (realPlace x)] 0)
    (hd : d ≠ 0) (hv : Tendsto (fun x => dy (f x.1) (realPlace x,u x.1 (realPlace x))) T (𝓝 d))
    (hf : Slow T realPlace (u ∘ Prod.fst) (f ∘ Prod.fst))
    (hs : ∀ i, Slow T realPlace (u ∘ Prod.fst) (p i ∘ Prod.fst))
    (hp : ∀ i,Tendsto (fun x => p i x.1 (realPlace x,u x.1 (realPlace x))) T (𝓝 (y i:ℂ)))
    (he : ∀ᶠ x in T,∀ᶠ z in 𝓝 (realPlace x),∀ i, p i x.1 (z,u x.1 z) = g x.1 z i)
    (hr : ∀ᶠ x in T,∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (g x.1 t)) = g x.1 t) :
    SeamJets m B y g := by
  have hq := Quiet.solve hf hu hd hv hz hl
  refine SeamJets.of_quiet hr fun i => (hq.apply (hs i) (hp i)).congr ?_
  exact he.mono fun _ hx => hx.mono fun _ he => he i

end Hilbert16.Flags.Layout.Deck
