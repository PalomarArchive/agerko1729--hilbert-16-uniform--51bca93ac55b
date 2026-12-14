module

public import Hilbert16.Flags.SeamExtend
public import Hilbert16.Flags.GaussianSeam

@[expose] public section

/-! Simultaneous analytic graphs over receding real inputs.
The fixed-ray assertions use separate thresholds at each order. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

structure Carrier (L : Layout f l n) (B : ℝ) (y : ι→ℝ)
    (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (g : α→E→Y) (y' : ι→ℝ) : Prop where
  charts : Charts (moving l B) y L bg P g
  states : ∀ N,State (moving l B) y g y' N
  fixedStates : ∀ N,∀ᶠ x in l,State (fixed x) y g y' N

lemma State.starts : State e y starts y N := by
  let p := fun i => (ContinuousLinearMap.proj i : Y →L[ℂ] ℂ)
  refine ⟨fun i => .of_forall fun x => ⟨((p i).analyticAt _).comp analyticAt_snd,.of_forall fun _ => rfl⟩,?_⟩
  intro i β m a u φ _ h
  refine ⟨h.regular.mono fun _ h => ((p i).analyticAt _).comp h.1,
    tendsto_pi_nhds.mp h.limit i,fun k hk hN => ?_⟩
  refine (tendsto_pi_nhds.mp (h.stops k hk hN) i).congr' ?_
  exact h.regular.mono fun _ hx => (DiscEstimate.project_jet hx.1 i k).symm

lemma Carrier.empty : Carrier L B y bg .empty starts y :=
  ⟨.of_forall fun _ => Chart.empty,fun _ => State.starts,fun _ => .of_forall fun _ => State.starts⟩

variable (h : Carrier L B y bg P g y')
include h

lemma Carrier.step [l.NeBot] (hf : Preparation L B y v F c g y') :
    Carrier L B y bg P₁ g₁ y' :=
  ⟨h.charts.step (hf.extensions 0).1.pivot,fun N => (hf.extensions N).1.state,
    fun N => (hf.extensions N).2.mono fun _ ht => ht.state⟩

lemma Carrier.seam (ha : Tendsto a m l) (hp : SeamJets m B y φ) :
    SeamJets m B y' (state g a φ) := State.seam h.states ha hp

lemma Carrier.rays (ha : Tendsto a m l) (hp : ∀ᶠ x in m,RayJets y (φ x) N) :
    ∀ᶠ x in m,RayJets y' (state g a φ x) N := State.rays (h.fixedStates N) ha hp

lemma Carrier.trace (ha : Tendsto a m l) (hp : SeamJets m B y φ) :
    ∀ᶠ x in late m B,∀ᶠ z in 𝓝 (x.2.re:ℂ),
      Solved L bg P (a x.1) (arc (φ x.1) z) (state g a φ x.1 z) := by
  let u : β × ℂ→ℝ := re ∘ Prod.snd
  let b : β × ℂ→α := a ∘ Prod.fst
  have he : Tendsto (fun z => (b z,u z)) (late m B) (moving l B) :=
    (ha.comp late.far).prodMk (tendsto_principal.mpr late.low)
  have hv : Curves (late m B) u (φ ∘ Prod.fst) y 0 := ⟨hp.regular,hp.limit,fun j hj _ => hp.jets j hj⟩
  filter_upwards [(hv.reaches he).eventually h.charts,hv.enter (a:=b),hp.regular] with x hh he hr
  rw [he] at hh
  exact (continuousAt_id.prodMk hr.1.continuousAt).eventually hh.near

end Hilbert16.Flags.RealProfile


