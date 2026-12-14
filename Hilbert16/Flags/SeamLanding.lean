module

public import Hilbert16.Flags.FibreControl
public import Hilbert16.Flags.ProfileLanding
public import Hilbert16.Flags.SeamArrival

@[expose] public section

/-! Forward-ray predictors satisfy the same exact scalar
constraints as the recovered moving state. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}


namespace Deck
variable {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {M : ℝ} {k : ℕ}
    (hc : L.FreezeContext M y bg) (hk : 0 < k) [l.NeBot]
include hc hk
section
variable {φ ψ : β→ℂ→ι→ℂ} {a : β→α} (ha : Tendsto a m l)
    (h : SolvedTrace P L bg a m B y φ ψ)
local notation "ρ" => (fun x => predictFrom k (φ x) (ψ x))
include h ha

theorem SolvedTrace.land_rays (hv : ∀ᶠ x in m,RayJets y (φ x) (k+2)) :
    ∀ᶠ x in m,∃ ht : L.FixedAnchor (a x), (∀ R:ℝ,P.Landing bg y (address ht R bg (ρ x)) (fun _ => φ x) k) ∧
      ∀ᶠ z in onward,∀ᶠ w in 𝓝 z,ρ x w-ψ x w ∈ P.offsets := by
  have ho := h.origin (d:=k) (ha:=ha) hc hk
  obtain ⟨C,hC⟩ := ho.seed.accurate
  filter_upwards [ha.eventually L.fixed_anchors,hv,individual ho.trace,individual hC,individual ho.target.reach,
    individual (h.pilot.within h.seam k)] with x hx hv ht hC he hw
  refine ⟨hx,?_,hw⟩
  intro R
  refine ⟨ht,⟨onward.real.eventually hv.regular,hv.limit.comp onward.real,
    fun j hj ht => (hv.jets j hj ht).comp onward.real,onward.height,C,hC⟩,
    hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  exact he.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩
end

section
variable {φ ψ : α × β→ℂ→ι→ℂ} (h : SolvedTrace P L bg Prod.fst (l ×ˢ m) B y φ ψ)
local notation "ρ" => (fun a x => predictFrom k (φ (a,x)) (ψ (a,x)))
include h

theorem SolvedTrace.land_batches (hv : ∀ᶠ a in l,Batch m y (fun x => φ (a,x)) (k+2)) :
    ∀ᶠ a in l,∃ ht : L.FixedAnchor a,(∀ R:ℝ,P.Landing bg y (addressFamily (e:=m) ht R bg (ρ a)) (fun x => φ (a,x.1)) k) ∧
      ∀ᶠ x in m ×ˢ onward,∀ᶠ w in 𝓝 x.2,ρ a x.1 w-ψ (a,x.1) w ∈ P.offsets := by
  have ho := h.origin (d:=k) (ha:=tendsto_fst) hc hk
  obtain ⟨C,hC⟩ := ho.seed.accurate
  filter_upwards [L.fixed_anchors,hv,forward_slice ho.trace,forward_slice hC,forward_slice ho.target.reach,
    forward_slice (h.pilot.within h.seam k)] with a hx hv ht hC he hw
  refine ⟨hx,?_,hw⟩
  intro R
  refine ⟨ht,⟨hv.regular,hv.limit,hv.stops,onward.height.comp tendsto_snd,C,hC⟩,
    hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  exact he.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩

end
end Deck
end Hilbert16.Flags.Layout
