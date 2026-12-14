module

public import Hilbert16.Flags.ProfileSnapshots

@[expose] public section

/-! A pointwise estimate valid on receding origins holds,
with one more input jet, at every sufficiently late fixed anchor. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

local notation "𝓜" => P.joint L B bg y d
local notation "𝓠" => P.pool L B bg y d
local notation "𝒯" => P.universeSample L B bg y d
local notation "𝕊" => Snapshot α n ι

def Pinned (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (Q : Fin (n+1) → 𝕊 → Prop) :=
  ∀ i,∃ δ>0,∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → Y},
    P.Landing bg y T φ d → (∀ᶠ x in m,T.anchor x ∈ W) → ∀ᶠ x in T.part A p i δ,Q i (frameAt T φ x)

variable {W : Set α} {Q : Fin (n+1) → Snapshot α n ι → Prop}

theorem Pinned.test (h : P.Pinned L bg y B A p d W Q) (ht : P.Landing bg y T φ d)
    (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,Q i (frameAt T φ x) := by
  obtain ⟨δ,hδ,h⟩ := h i
  exact (TestPath.small_parameters hδ).mono fun _ hu => (h ht ha).filter_mono (part_mono hu.2)

theorem pin_sample (h : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (𝒯).part A p i δ,Q i x) :
    ∃ W ∈ l,P.Pinned L bg y B A p (d+1) W Q := by
  let R (i : Fin (n+1)) (δ : ℝ) (x : 𝕊) := x.place ∈ L.targetActive x.anchor x.path A B p i δ → Q i x
  have hh (i : Fin (n+1)) : ∃ W ∈ l,∃ δ>0,∀ᶠ x in 𝓠,x.anchor ∈ W → R i δ x := by
    obtain ⟨δ,hδ,h⟩ := (eventually_mem_nhdsWithin.and (h i)).exists
    have he : ∀ᶠ x in 𝓜,R i δ x := eventually_inf_principal.mp h
    obtain ⟨s,hs,t,ht,he⟩ := mem_inf_iff.mp he
    obtain ⟨W,hW,hu⟩ := mem_comap.mp ht
    refine ⟨W,hW,δ,hδ,?_⟩
    refine Filter.Eventually.mono (show ∀ᶠ x in 𝓠,x ∈ s from @hs) ?_
    intro x hx hw
    change x ∈ {x | R i δ x}
    rw [he];exact ⟨hx,hu hw⟩
  choose W hW δ hδ hr using hh
  refine ⟨{a | ∀ i,a ∈ W i},eventually_all.mpr hW,fun i => ⟨δ i,hδ i,?_⟩⟩
  intro β m T φ ht ha
  apply eventually_inf_principal.mpr
  filter_upwards [ht.pooled.eventually (hr i),ha] with x hx ha
  exact hx (ha i)

end Profile
end Hilbert16.Flags.Layout
