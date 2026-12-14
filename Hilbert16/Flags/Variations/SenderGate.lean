module

public import Hilbert16.Flags.Intrinsic.GateAnchors
public import Hilbert16.Flags.Variations.SourceSweep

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

variable [l.NeBot] {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  {G : Set (L.RaySet bg y)} {A B p : ℝ} {d k r u : ℕ} {V W : Set α}

omit [l.NeBot] in
theorem PinAccuracy.subset (h : P.PinAccuracy L bg y B A p d W r u) (hv : V⊆W) :
    P.PinAccuracy L bg y B A p d V r u := by
  intro i
  obtain ⟨δ,hδ,ht⟩ := h i
  exact ⟨δ,hδ,fun {_ _ _ _} hu ha => ht hu (ha.mono fun _ h => hv h)⟩

theorem Returns.subset (h : P.Returns L bg y B A p d W S E G) (hv : V⊆W) :
    P.Returns L bg y B A p d V S E G :=
  fun {_ _ _ _ _} hu ha => h hu (ha.mono fun _ h => hv h)

theorem Sender.weaken (h : P.Sender S E G A B p d W) (hk : d≤k) (hv : V⊆W) :
    P.Sender S E G A B p k V := by
  obtain ⟨hu,a,b,c,ha,hd,hc,he,hr,hs⟩ := h
  exact ⟨hu.trans (Nat.cast_le.mpr hk),a,b,c,ha,hd.trans hk,hc,he.trans hk,hr.subset hv,hs.subset hv⟩

theorem Restorable.sender (h : P.Restorable L bg y A (p+2) r (fun _ => B)) (hd : 0<d) (hw : W∈l)
    (hr : P.Returns L bg y B A (p+2) d W S E G) : ∃ V∈l,∃ k,P.Sender S E G A B p k V := by
  obtain ⟨e,he,V,hV,ht⟩ := h.pins (r+1)
  obtain ⟨q,hq⟩ := exists_nat_gt (p+1)
  refine ⟨V∩W,inter_mem hV hw,max q (max d e),hq.le.trans (Nat.cast_le.mpr (le_max_left ..)),e,r,d,he,?_,hd,?_,
    ht.subset inter_subset_left,hr.subset inter_subset_right⟩ <;> omega

theorem SupportsSweeps.late {M : ℝ} (hc : L.FreezeContext M y bg)
    (h : ∀ B p,2≤p → ∀ᶠ A in atTop,∃ W∈l,∃ k,P.Sender S E G A B p k W) :
    ∀ᶠ t in atTop,P.SupportsSweeps S E G t := by
  filter_upwards [PanelGate.gate_with_order h,eventually_ge_atTop (PanelGate.basic l M)] with t ht hg A B p d k hp hA
  obtain ⟨W,_,hW,u,hu,hh⟩ := ht _ _ _ _ _ hp hA
  exact ⟨M,hc,(hA.weaken hg).1,hh.weaken hu hW⟩

end Hilbert16.Flags.Layout.Profile
