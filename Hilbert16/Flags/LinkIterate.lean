module

public import Hilbert16.Flags.LinkTransport
public import Hilbert16.Flags.Intrinsic.ColumnDomain
public import Hilbert16.Flags.Intrinsic.Transitions

@[expose] public section

/-! A scalar solve preserves the stored differential data and transports tests on arbitrarily small ordinary neighbourhoods. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable [l.NeBot] {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {F : (ι→ℂ)→L[ℂ]ℂ} {g' : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "N" => P.step v D
local notation "R'" => rawTriple L bg y N g' (Profile.ordinary N L bg)
variable (h : Readiness L bg y P g M) (h' : Readiness L bg y (P.step v D) g' M)
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
variable {C : L.Register bg y} {J : Set (ι→ℂ)}
local notation "𝒯" => (P.motion L bg v)
local notation "𝓑" => lift y
include h h' hf


omit hf [l.NeBot] in
theorem Readiness.next_domain (hj : b ⁻¹' J ∈ 𝓝 𝓑) :
    (N).ordinary L bg ⁻¹' J ∈ 𝓝 𝓑 := by
  have hu : Tendsto ((N).ordinary L bg) (𝓝 𝓑) (𝓝 𝓑) :=
    by simpa only [h'.ready.value] using (h'.ready.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  filter_upwards [hu.eventually hj,h'.ready.near (L:=L) (bg:=bg),hu.eventually (h.ready.fixed (L:=L) (bg:=bg))]
    with u hj he hw
  let z := (N).ordinary L bg u
  have hz : P.solves 0 (0,z) := (h.ready.same (x:=(0,z)) (x':=Profile.point L bg (0,u) z) rfl).mpr he.2.1
  change b z ∈ J at hj
  change (N).ordinary L bg u ∈ J
  rw [←hw hz]; exact hj

theorem Readiness.next_saved (hj : b ⁻¹' J ∈ 𝓝 𝓑)
    (hs : ∀ᶠ t in atTop,P.Safety (h.gate t) ∧ ∀ w,P.Limited (h.gate t) w)
    (hx : ∀ᶠ t in atTop,P.Archived (h.gate t) J ∧ (N).Archived (h.gate t) J ∧
      (h.gate t).panel.Fits J D ∧ (𝒯).UnitSlopes L bg D (h.gate t) J ∧
      ∃ E : (𝒯).Derivative L bg D (h.gate t) J,(h.gate t).Limits E.tree (E.tree.centerValue 𝓑)) :
    h'.Saved ∧ h.CarriesTo h' := by
  constructor
  · obtain ⟨t,⟨hs,hv⟩,hp,hq,hf',hi,E,ht⟩ := (hs.and hx).exists
    obtain ⟨u,hu⟩ := (h.next_transport h' hf hs (hv v) hp.1 (h.mem_target hj) hf' hi E ht).exists
    exact ⟨J,h.next_domain h' hj,u,hq.transport Subset.rfl hu⟩
  intro K hk
  have hj' : b ⁻¹' (J∩K) ∈ 𝓝 𝓑 := inter_mem hj hk
  filter_upwards [hs,hx] with t hs hx
  obtain ⟨hp,_,hf',hi,E,ht⟩ := hx
  have he := Register.Refines.refl (h.gate t)
  have hm : J∩K ⊆ J := inter_subset_left
  obtain ⟨u,hu⟩ := (h.next_transport h' hf hs.1 (hs.2 v) (hp.restrict he hm).1 (h.mem_target hj')
    ⟨hf'.legal.restrict hm,hf'.checked⟩ (hi.restrict he hm) (E.restrict he hm) ht).exists
  exact ⟨u,J∩K,inter_subset_right,hj',hu _ le_rfl⟩

end Hilbert16.Flags.RealProfile
