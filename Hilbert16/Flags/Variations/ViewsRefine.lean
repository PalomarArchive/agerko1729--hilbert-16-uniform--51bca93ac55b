module

public import Hilbert16.Flags.Variations.ViewsCost
public import Hilbert16.Flags.Intrinsic.RegisterRestriction

@[expose] public section

/-! Restriction of a pair retains its phase, proximity,
and active observations. -/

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

variable {u : β → Point n (ι→ℂ)} {k : Fin (n+1)} {j e : Junction n (ι→ℂ)}
  {R S : L.Register bg y}

omit [l.NeBot] in
lemma Matched.restriction (h : L.Matched bg i j) (he : e.Refines j) : L.Matched bg i e := by
  refine ⟨he.read (fun w a _ => w=coord i a) h.1,fun hi => ?_⟩
  have hh := h.2 hi
  refine ⟨he.read (fun _ a b => L.Balanced bg b ∧ ∀ k,¬L.dep k → a.1 k=b.1 k) hh.equalFree,
    fun k => he.read (fun _ a b => ‖b.2-a.2‖ ≤ |(recoveredPlace a).im|^k) (hh.powers k),?_⟩
  intro k hk E hE
  exact he.read (fun _ a b => coord k b-coord k a ∈ E) (hh.close k hk hE)

namespace Register
omit [l.NeBot] in
theorem Refines.linked (h : S.Refines R) (hl : R.Linked) : S.Linked := by
  intro i e he
  obtain ⟨j,hj,hk⟩ := h.2 _ he
  obtain ⟨hp,s,u,v,d,B,C,p,P,Q,ha,hb,hp',hh⟩ := hl _ _ hj
  exact ⟨hp.restriction hk,s,u,v,d,B,C,p,P,Q,ha,hb,hp',hk.before.trans hh⟩

variable (hl : R.Linked) (ho : R.Watches hc) (he : e ∈ R.restrictions.edge i.val)
include hl he
omit [l.NeBot] in
theorem restricted_match : L.Matched bg i e := by
  obtain ⟨j,hj,h⟩ := he
  exact (hl i j hj).1.restriction h

include ho
theorem restricted_upper (h : map u m ≤ map e.before e.l) : R.Views i i u m := by
  obtain ⟨j,hj,hh⟩ := he
  exact views_upper hc hl ho hj (h.trans hh.before)

theorem restricted_lower (hk : k.val+1=i.val) (h : map u m ≤ map e.after e.l) : R.Views i k u m := by
  obtain ⟨j,hj,hh⟩ := he
  exact views_lower hc hl ho hj hk (h.trans hh.after)

end Register
end Hilbert16.Flags.Layout

