module

public import Hilbert16.Flags.Variations.SidePaired
public import Hilbert16.Flags.Variations.ObservedLimit

@[expose] public section

/-! Pooled overlaps retain proximity to every order in
angular height, without a common ordinary exponential rate. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

variable {E : Set (TestPath.FixedSet L bg y)} {S : Set (Deck.SampleSet L bg y)} {j : Junction n (ι→ℂ)}

omit [l.NeBot] in
lemma Paired.mono {s : Filter β} {u v : β → X} (h : L.Paired bg i u v m) (he : s ≤ m) :
    L.Paired bg i u v s := h.pull (tendsto_id.mono_left he)

def Matched (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (j : Junction n Y) :=
  j.phase =ᶠ[j.l] coord i ∘ j.before ∧ (i ≠ 0 → L.Paired bg i j.before j.after j.l)

def Register.Linked (R : L.Register bg y) :=
  ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,L.Matched bg i j ∧ ∃ side,L.SingleBorder y bg i side (map j.before j.l)

theorem Register.Linked.observed {R : L.Register bg y} (h : R.Linked) : (R.observed hc).Linked := h

namespace TestPath.FixedSet
variable {P : TestPath.FixedSet L bg y}
theorem Linked.flank_paired (h : P.Linked) (hi : i≠0) :
    L.Paired bg i (P.inputs (i.val+1)) (P.inputs i.val) (P.T.moving.flank i 0) :=
  h.2.paired P.hc P.hA P.hU (P.hv i) hi

theorem Linked.matched (h : P.Linked) (i : Fin (n+1)) : L.Matched bg i (P.joint i) :=
  ⟨(h.1 i).filter_mono (P.T.moving.narrow_flank i 0),fun hi => (h.flank_paired hi).mono (P.T.moving.narrow_flank i 0)⟩
end TestPath.FixedSet

namespace Outward
variable {γ : Type} {T : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) γ)}
local notation "Ω" => TracePoint n (ι→ℂ) γ

omit [l.NeBot] in
theorem Projects.paired (h : (collect (L:=L) (bg:=bg) (y:=y) T).Projects i j)
    (ht : ∀ e ∈ T i,L.Paired bg i e.j.before e.j.after e.j.l) :
    L.Paired bg i j.before j.after j.l := by
  have hp : L.Paired bg i (TracePoint.before : Ω → X) TracePoint.after (gather T i) := by
    refine ⟨(gathered T).mpr fun e he => (ht e he).equalFree,
      fun k => (gathered T).mpr fun e he => (ht e he).powers k,?_⟩
    intro k hk s hs
    exact (gathered T).mpr fun e he => (ht e he).close k hk hs
  obtain ⟨t,h⟩ := h.2
  exact hp.pull (h.mono_right inf_le_left)

theorem mixed_paired (hr : ∀ P ∈ E,P.Linked) (hi : i≠0) :
    ∀ e ∈ samples S E i,L.Paired bg i e.j.before e.j.after e.j.l := by
  rintro e (⟨P,hp,s,hs,ht,rfl⟩|⟨P,hp,hs,ht,rfl⟩)
  · exact P.H.paired P.base hi ht
  exact (hr P hp).flank_paired hi

theorem inner_matched (hr : ∀ P ∈ E,P.Linked)
    (h : j ∈ (Deck.SampleSet.register S (TestPath.FixedSet.register E)).edge i.val) : L.Matched bg i j := by
  rcases h with ⟨P,hp,k,hk,rfl⟩|⟨P,hp,k,hk,s,hs,ht,rfl⟩
  · have he := Fin.ext hk
    subst k;exact (hr _ hp).matched i
  have he := Fin.ext hk
  subst k;exact ⟨.rfl,fun hi => P.H.paired P.base hi ht.1⟩

omit [l.NeBot] in
theorem testing_linked {R : L.Register bg y}
    (hr : ∀ i : Fin (n+1),∀ j ∈ R.edge i.val,L.Matched bg i j)
    (ht : ∀ i : Fin (n+1),i≠0 → ∀ e ∈ T i,L.Paired bg i e.j.before e.j.after e.j.l) :
    ((collect (L:=L) (bg:=bg) (y:=y) T).testing R).Linked := by
  rintro i j ⟨hj,k,hk,side,ha⟩
  have he := Fin.ext hk
  subst k
  refine ⟨?_,side,ha⟩
  rcases hj with hj|⟨k,hk,hp⟩
  · exact hr _ _ hj
  have he := Fin.ext hk
  subst k;exact ⟨hp.1,fun hi => hp.paired (ht _ hi)⟩

theorem single_paired (hr : ∀ P ∈ E,P.Linked) : (single S E).Linked :=
  testing_linked (fun _ _ => inner_matched hr) (fun _ => mixed_paired hr)

end Outward
end Hilbert16.Flags.Layout



