module

public import Hilbert16.Flags.Intrinsic.RegisterLimits
public import Hilbert16.Flags.Intrinsic.SightRestriction
public import Hilbert16.Flags.Intrinsic.JunctionRestriction

@[expose] public section

/-! Arbitrary filters of matching raw inputs may replace
the full filter of any of the registered tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q} {c : ℂ} {J : Set (ι→ℂ)}

def restrictions : L.Register bg y where
  active i := {s | ∃ p ∈ C.active i,s.Refines p}
  edge q := {s | ∃ p ∈ C.edge q,s.Refines p}

def Refines (Q : L.Register bg y) := C.Fewer Q.restrictions

lemma Refines.refl : C.Refines C :=
  ⟨fun _ s hs => ⟨s,hs,Sight.Refines.refl _⟩,fun _ j hj => ⟨j,hj,Junction.Refines.refl _⟩⟩

variable {C} {P Q : L.Register bg y}

lemma Fewer.refines (h : C.Fewer P) : C.Refines P :=
  ⟨fun i _ hs => (Refines.refl P).1 i (h.1 i hs),fun i _ hs => (Refines.refl P).2 i (h.2 i hs)⟩

lemma Refines.trans (h : C.Refines P) (k : P.Refines Q) : C.Refines Q := by
  constructor
  · intro i s hs
    obtain ⟨p,hp,hr⟩ := h.1 i hs
    obtain ⟨r,hs,ht⟩ := k.1 i hp
    exact ⟨r,hs,hr.trans ht⟩
  intro i j hj
  obtain ⟨p,hp,hr⟩ := h.2 i hj
  obtain ⟨r,hs,ht⟩ := k.2 i hp
  exact ⟨r,hs,hr.trans ht⟩

theorem Refines.first {M : ℝ} (h : C.Refines (Register.first L M bg y)) : C.Fewer (Register.first L M bg y) := by
  constructor
  · intro i s hs
    obtain ⟨v,hv,he⟩ := h.1 i hs
    exact he.first hv
  intro q t ht
  obtain ⟨v,hv,he⟩ := h.2 q ht
  exact he.first hv

theorem Refines.fields (h : C.Refines P) : P.panel.fields q ≤ C.panel.fields q := by
  intro F hF
  refine C.fields_iff.mpr fun i hi s hs => ?_
  obtain ⟨p,hp,hr⟩ := h.1 i hs
  exact hr.tests (P.fields_iff.mp hF i hi p hp)

theorem Refines.checked (h : C.Refines P) (hu : P.panel.Checked U) : C.panel.Checked U := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    refine ⟨h.fields hu.1,fun j hj => ?_,fun t => ih (hu.2.2 t)⟩
    obtain ⟨p,hp,hr⟩ := h.2 _ hj
    exact hr.crosses (hu.2.1 p hp)

theorem Refines.ends (h : C.Refines P) (hu : P.EndsIn J) : C.EndsIn J := by
  intro j hj
  obtain ⟨p,hp,hr⟩ := h.2 _ hj
  exact hr.read (fun _ _ w => w.2 ∈ J) (hu p hp)

theorem Refines.limits (h : C.Refines P) (hu : P.Limits U c) : C.Limits U c := by
  constructor
  · intro i hi s hs
    obtain ⟨p,hp,hr⟩ := h.1 _ hs
    exact hr.reaches (hu.active _ hi p hp)
  · intro i hi j hj
    obtain ⟨p,hp,hr⟩ := h.2 _ hj
    intro S hs
    exact hr.read (fun _ _ w => (U.centralBranch i.val).root w ∈ S) ((hu.edge _ hi p hp).eventually hs)
  intro i hi j hj t ht ht' d
  obtain ⟨p,hp,hr⟩ := h.2 _ hj
  exact hr.term (hu.exclude _ hi p hp t ht ht' d)

end Hilbert16.Flags.Layout.Register
