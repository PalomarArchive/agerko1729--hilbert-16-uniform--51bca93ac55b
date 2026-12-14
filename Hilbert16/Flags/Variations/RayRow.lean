module

public import Hilbert16.Flags.Variations.RayInput
public import Hilbert16.Flags.Variations.Defect
public import Hilbert16.Flags.ProfileAnchor

@[expose] public section

/-! Recenter a captured row on its true solved input and transport
its smoothness and cutoff estimates back to the ray. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "M" => H.masks

def raySite (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (a : α) (seed : ℂ → Y) (t : ℂ) := L.jointPoint bg a (t,P.rayRow L bg i a seed t)

local notation "𝒜" => fun r => rayInput L bg i (a r) (seed r)
local notation "𝒟" => fun r => rayInput L bg i (a r) (pilot g z t r)
local notation "𝓡" => P.restore L bg (i.val+1)

structure SolvedRay (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (m : Filter κ) (a : κ → α) (t : κ → ℂ)
    (seed g : κ → ℂ → Y) (z : κ → X) : Prop where
  value : ∀ᶠ r in m,z r = P.raySite L bg i (a r) (seed r) (t r)
  captured : ∀ᶠ r in m,∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a r) (seed r) (t r)) s
  source : ∀ᶠ r in m,ContinuousAt (rayInput L bg i (a r) (seed r)) (t r)
  offset : ∀ᶠ r in m,∀ᶠ u in 𝓝 (t r),seed r u - g r u ∈ P.offsets

theorem SolvedRay.live (hr : P.SolvedRay L bg i m a t seed g z)
    (hp : P.Healthy bg H) (h : Active H bg y) (hg : RayPilot H a g) :
    (M).Live t (fun r => P.rayRow L bg i (a r) (seed r)) := by
  have hz : ∀ᶠ r in m,z r = L.jointPoint bg (a r) (t r,(z r).2) :=
    hr.value.mono fun r h => by rw [h];rfl
  have hd := hg.live h hz
  have he : lowerPoint i ∘ z =ᶠ[m] Reexpansion.read (𝒟) t := by
    filter_upwards [hz] with r hr
    change lowerPoint i (z r) = lowerPoint i (L.jointPoint bg (a r) (t r,pilot g z t r (t r)))
    rw [pilot_value,← hr]
  apply ((hp.live.shift he).comp hd).congr
  filter_upwards [hr.value,hr.captured,hr.source,hr.offset,hp.localRoot,he,(hd.exp 0).regular]
    with r hv hh hc ho hf he hd
  obtain ⟨b,hb⟩ := hh
  have hr : 𝓡 ((𝒜) r (t r)) = (z r).2 := by rw [hv];rfl
  have hy : (z r).2 - g r (t r) ∈ P.offsets := by
    have ht : (z r).2 - seed r (t r) ∈ P.offsets := by rw [← hr];exact hb.here.1
    simpa only [sub_add_sub_cancel] using offset_add ht ho.self_of_nhds
  have h₁ : Tendsto ((𝒟) r) (𝓝 (t r)) (𝓝 (lowerPoint i (z r))) := by
    change lowerPoint i (z r) = (𝒟) r (t r) at he
    rw [he];exact hd.continuousAt.tendsto
  rw [← hr] at hf
  apply EventuallyEq.symm
  apply hb.relocate hf hc.tendsto h₁
  filter_upwards [ho] with u hu
  constructor
  · intro j hj
    simp only [rayInput,lowerPoint,jointPoint,L.jointPath_free hj (fun _ _ => 0),comp_apply]
  change g r u + ((z r).2-g r (t r)) - seed r u ∈ P.offsets
  rw [show g r u + ((z r).2-g r (t r)) - seed r u = ((z r).2-g r (t r))-(seed r u-g r u) by abel]
  exact offset_sub hy hu

end Hilbert16.Flags.Layout.Profile



