module

public import Hilbert16.Flags.FiniteQuiet
public import Hilbert16.Flags.ArcContact
public import Hilbert16.Flags.IndividualRay

@[expose] public section

/-! Preservation of the predictor hypothesis on an individual
ray. Only finitely many horizontal slices enter each order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify ImplicitJet DiscEstimate
variable {ι : Type} [Fintype ι] {y : ι → ℝ} {N : ℕ} {g : ℂ → ι → ℂ}
local notation "T" => (atTop : Filter ℝ)
local notation "z" => Complex.ofReal

theorem RayJets.of_quiet
    (hr : ∀ᶠ x : ℝ in T,∀ᶠ t:ℝ in 𝓝 x,lift (retract (g t)) = g t)
    (h : ∀ i,QuietThrough T z (fun _ t => g t i) (y i) N) :
    RayJets y g N := by
  have ha : ∀ᶠ x : ℝ in T,AnalyticAt ℂ g (x:ℂ) :=
    (eventually_all.mpr fun i => (h i).hol).mono fun _ hx => AnalyticAt.pi hx
  refine ⟨ha.and hr,tendsto_pi_nhds.mpr (fun i => (h i).limit),?_⟩
  intro k hk hN
  refine tendsto_pi_nhds.mpr fun i => ((h i).positive k hk hN).congr' ?_
  exact ha.mono fun _ hx => project_jet hx i k

variable {u : ℂ → ℂ} {f : V → ℂ} {p : ι → V → ℂ} {c d : ℂ}

theorem RayJets.implicit
    (hu : ∀ᶠ x in T,AnalyticAt ℂ u (z x))
    (hl : Tendsto (u ∘ z) T (𝓝 c))
    (hz : ∀ᶠ x in T,read f u =ᶠ[𝓝 (z x)] 0)
    (hd : d ≠ 0) (hv : Tendsto (fun x => dy f (z x,u (z x))) T (𝓝 d))
    (hf : SlowThrough T z (fun _ => u) (fun _ => f) N)
    (hs : ∀ i, SlowThrough T z (fun _ => u) (fun _ => p i) N)
    (hp : ∀ i,Tendsto (fun x => p i (z x,u (z x))) T (𝓝 (y i:ℂ)))
    (he : ∀ᶠ x in T,∀ᶠ w in 𝓝 (z x),∀ i, p i (w,u w) = g w i)
    (hr : ∀ᶠ x in T,∀ᶠ t:ℝ in 𝓝 x,lift (retract (g t)) = g t) :
    RayJets y g N := by
  have hq := QuietThrough.solve hf hu hd hv hz hl
  refine RayJets.of_quiet hr fun i => (hq.apply (hs i) (hp i)).congr ?_
  exact he.mono fun _ hx => hx.mono fun _ he => he i

end Hilbert16.Flags.Layout.Deck


