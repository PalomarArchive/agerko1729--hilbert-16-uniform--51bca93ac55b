module

public import Hilbert16.Flags.Variations.ThreadStep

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

variable [l.NeBot] {M : ℝ} (hc : L.FreezeContext M y bg) (ho : C.Watches hc)
  (hp : P.valid L bg C J) (hg : P.Safety C) (ht : P.OrdinaryReady (lift y)) (hy : lift y ∈ J)
include h hc ho hp hg ht hy

theorem discs (hj : j∈(𝓦).edge i.val) :
    Nonempty ((𝓦).panel.TwoDiscs J i.val ((T).sense L bg) j ((T).chargeSpeed L bg i.isLt)) := by
  rcases hj with hj|⟨e,he,k,hk,s,hs,hw,rfl⟩
  · have hn : NearPhase j.l j.phase j.phase := ⟨0,.of_forall fun _ => by simp⟩
    have hh := h.sweep i j hj
    exact h.discs_at hc ho hp hg ht hy hj (s:=0) (.zero (.of_forall fun _ => rfl))
      hn j.before j.after hh.starts hh.starts' (.inl hj)
  have he' := Fin.ext he
  subst e
  exact h.discs_at hc ho hp hg ht hy hk hs hw _ _ .rfl .rfl (h.shifted hk hs)

theorem differentiate (hq : q ≤ n+1) :
    (𝓦).panel.Differentiates J ((T).sense L bg) (T).atTip q := by
  have hv := h.valid hp
  exact (hv.2 v).differentiate_discs hv.1 hq fun s hs j hj =>
    h.discs hc ho hp hg ht hy (i:=top hs) hj

theorem derivative {D : Tree n Y q} (hq : q ≤ n+1) (hD : C.panel.Fits J D) :
    ∃ E : Tree n Y q,R.panel.Fits J E ∧ E.root = (T).sense L bg q D.root ∧
      (D.Clean → E.Clean ∧ E.centerValue = (T).atTip D.centerValue ∧ Panels.Central ((T).sense L bg) D E) := by
  obtain ⟨E,he,hv,hu⟩ := h.differentiate hc ho hp hg ht hy hq _ (h.fits hD)
  exact ⟨E,h.subset.fits he,hv,hu⟩

end Threaded
end Hilbert16.Flags.Layout.Profile
