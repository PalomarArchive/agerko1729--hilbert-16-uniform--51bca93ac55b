module

public import Hilbert16.Flags.Variations.ChordRegistered
public import Hilbert16.Flags.Variations.ViewsRefine

@[expose] public section

/-! A smaller set of junctions can be enlarged by all sufficiently
short translations in one ordinary direction. The fields still
satisfy the original active tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify TrialSegment Implicit
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {P : Profile n ι} {C R : L.Register bg y} {v : ι→ℂ} {J : Set (ι→ℂ)}
  {j k : Junction n (ι→ℂ)} {s : j.ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)

variable [l.NeBot] {M N : ℝ} (hc : L.FreezeContext M y bg) (hc' : L.FreezeContext N y bg)
attribute [local irreducible] sampleBorder

namespace Register

/-- The endpoints may be represented by different earlier junctions. -/
structure Projected (R C : L.Register bg y) : Prop where
  active : ∀ i,R.active i ⊆ C.restrictions.active i
  before : ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,∃ k ∈ C.edge i.val,map j.before j.l ≤ map k.before k.l
  after : ∀ i : Fin (n+1),i≠0 → ∀ j ∈ R.edge i.val,∃ k ∈ C.edge i.val,map j.after j.l ≤ map k.after k.l

omit [l.NeBot] in
theorem Refines.projected (h : R.Refines C) : R.Projected C := by
  refine ⟨h.1,fun i j hj => ?_,fun i _ j hj => ?_⟩
  · obtain ⟨k,hk,ht⟩ := h.2 _ hj
    exact ⟨k,hk,ht.before⟩
  obtain ⟨k,hk,ht⟩ := h.2 _ hj
  exact ⟨k,hk,ht.after⟩

include hc hc'

theorem projected_border {β γ : Type} {m : Filter β} {r : Filter γ} {u : β→X} {w : γ→X}
    {a b : Bool} {k : Fin (n+1)} (hk : k=i ∨ k=prev i) (hu : Tendsto u m (L.sampleBorder y bg i a))
    (hw : Tendsto w r (L.sampleBorder y bg i b)) (ht : map u m ≤ map w r) :
    (borderSight hc' hk hu).Refines (borderSight hc hk hw) := by
  refine Sight.Refines.of_mono (.of_forall fun _ => ?_)
  let g := fun x : X => (x,recoveredPlace x)
  have h : map g (map u m) ≤ map g (map w r) := map_mono ht
  rw [map_map,map_map] at h
  exact h

theorem Projected.observed (h : R.Projected C) (hl : C.Linked) :
    ∀ i,(R.observed hc').active i ⊆ (C.observed hc).restrictions.active i := by
  intro i s hs
  rcases hs with hs|⟨j,hj,side,hu,rfl⟩|⟨p,j,hj,hp,hh,side,hu,rfl⟩
  · obtain ⟨u,hu,h₁⟩ := h.active _ hs
    exact ⟨u,.inl hu,h₁⟩
  · obtain ⟨k,hk,ht⟩ := h.before _ _ hj
    obtain ⟨e,hb⟩ := (hl _ _ hk).2
    exact ⟨_,.inr (.inl ⟨k,hk,e,hb,rfl⟩),projected_border hc hc' (.inl rfl) hu.le hb.le ht⟩
  have hp' : p≠0 := by intro he;rw [he,Fin.val_zero] at hp;omega
  obtain ⟨k,hk,ht⟩ := h.after p hp' _ hj
  obtain ⟨ha,e,hb⟩ := hl _ _ hk
  have he := (ha.2 hp').single hc hb
  exact ⟨_,.inr (.inr ⟨p,k,hk,hp,hh,e,he,rfl⟩),projected_border hc hc' (.inr hh) hu.le he.le ht⟩

theorem Projected.fields (h : R.Projected C) (hl : C.Linked) :
    (C.observed hc).panel.fields q ≤ (R.observed hc').panel.fields q := by
  intro F hF
  refine (R.observed hc').fields_iff.mpr fun i hi s hs => ?_
  obtain ⟨u,hu,h₁⟩ := h.observed hc hc' hl i hs
  exact h₁.tests ((C.observed hc).fields_iff.mp hF i hi u hu)

theorem Refines.observed (h : R.Refines C) (hl : C.Linked) :
    (R.observed hc').Refines (C.observed hc) := ⟨h.projected.observed hc hc' hl,h.2⟩

end Register
end Hilbert16.Flags.Layout
