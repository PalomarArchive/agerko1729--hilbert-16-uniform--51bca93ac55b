module

public import Hilbert16.Flags.Variations.ThreadDerivative
public import Hilbert16.Flags.ProfileCarry

@[expose] public section

/-! A smaller set of junctions can be enlarged by all sufficiently
short translations in one ordinary direction. The fields still
satisfy the original active tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify TrialSegment Implicit
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {P : Profile n ι} {C R : L.Register bg y} {v : ι→ℂ} {J : Set (ι→ℂ)}
  {j k : Junction n (ι→ℂ)} {s : j.ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "𝒜" => (fun x => P.arc L bg i v (j.before x))
local notation "𝒢" => (fun x => P.swing L bg i v (j.after x))
local notation "ℰ" => (discs j.l (radiusAt i ∘ j.before))
local notation "Z" => (Complex.re ∘ j.phase)
local notation "T" => (P.motion L bg v)
attribute [local irreducible] sampleBorder

namespace Threaded
variable (h : P.Threaded C R v) {W : j.ι→ℂ}
local notation "𝓦" => (P.thread C R v)

variable {H : L.Register bg y} {D : Tree n (ι→ℂ) (n+1)} {K : Set (ι→ℂ)}
  {F : (ι→ℂ)→L[ℂ]ℂ}
include h

theorem unit (ht : (T).UnitSlopes L bg D C J) : (T).UnitSlopes L bg D 𝓦 J :=
  ⟨ht.tip,fun q hq => h.uncharged (ht.row q hq)⟩

theorem across (ha : P.Across C H J v D F)
    (he : ∀ i : Fin (n+1),∀ j∈H.edge i.val,P.retie L bg i v F j∈R.restrictions.edge i.val) :
    P.Across 𝓦 H J v D F := by
  refine ⟨ha.1,fun i j hj => ?_⟩
  obtain ⟨k,hk,hu⟩ := he i j hj
  obtain ⟨_,ht,hh,hl,hr⟩ := ha.2 i j hj
  refine ⟨Panels.closure_refines (h.subset.2 _ hk) hu,?_,hh,hl,hr⟩
  obtain ⟨hs,m,hm,hd,hp⟩ := ht
  refine ⟨hs,m,hm,?_,hp⟩
  unfold Panels.DiscTrial
  rw [trialRing]
  exact hd

variable [l.NeBot] {M : ℝ} (hc : L.FreezeContext M y bg) (ho : C.Watches hc)
  (hp : P.valid L bg C J) (hg : P.Safety C) (ht : P.OrdinaryReady (lift y)) (hy : lift y ∈ J)
include hc ho hp hg ht hy

theorem transport (ha : P.Across C H J v D F)
    (he : ∀ i : Fin (n+1),∀ j∈H.edge i.val,P.retie L bg i v F j∈R.restrictions.edge i.val)
    (hd : C.panel.Fits J D) (hD : D.Clean) (hi : (T).UnitSlopes L bg D C J) (hk : K⊆J) :
    ∀ q ≤ n+1,C.panel.Transports H.panel J K q := by
  have hh := (h.across ha he).transport (fun _ hq => h.differentiate hc ho hp hg ht hy hq)
    (h.fits hd) hD (h.unit hi) hy hk
  exact fun q hq E hE => hh q hq E (h.fits hE)

theorem slope (hd : C.panel.Fits J D) (hD : D.Clean) :
    Nonempty ((T).Derivative L bg D R J) := by
  obtain ⟨E,he,hr,hc⟩ := h.derivative hc ho hp hg ht hy le_rfl hd
  obtain ⟨hE,hu,hv⟩ := hc hD
  exact ⟨E,he,hE,hu,fun _ hq => hv.branch hr hq⟩

end Threaded
end Hilbert16.Flags.Layout.Profile
