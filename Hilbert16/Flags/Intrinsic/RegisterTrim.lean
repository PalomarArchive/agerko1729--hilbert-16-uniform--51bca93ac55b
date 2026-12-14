module

public import Hilbert16.Flags.Intrinsic.RegisterTuple

@[expose] public section

/-! Compact and crossing tests for the canonical clean tree.
Its actual function is unchanged. Only the terminal branch
requires the pair of values to agree on the test set. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify Expansion
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {q : ℕ} {J K : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q} {S : Set ℂ}

def Fewer (C' : L.Register bg y) :=
  (∀ i,C.active i ⊆ C'.active i) ∧ (∀ i,C.edge i ⊆ C'.edge i)

def EndsIn (J : Set (ι→ℂ)) := ∀ j ∈ C.edge 0,∀ᶠ z in j.l,(j.after z).2 ∈ J

def Excludes : {q : ℕ} → Tree n (ι→ℂ) q → Prop
  | 0,_ => True
  | q+1,D => (∀ j ∈ C.edge q,∀ t ∈ D.support.set,t < 0 →
      ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase D t) d) ∧
      Excludes (D.next 0)

variable {C} {C' : L.Register bg y}

theorem Fewer.checked (h : C.Fewer C') (ht : C'.panel.Checked D) : C.panel.Checked D := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    exact ⟨C'.mono h.1 ht.1,fun j hj => ht.2.1 j (h.2 _ hj),fun t => ih (ht.2.2 t)⟩

lemma Fewer.fits (h : C.Fewer C') (ht : C'.panel.Fits J D) : C.panel.Fits J D :=
  ⟨ht.legal,h.checked ht.checked⟩

lemma EndsIn.terminal (h : C.EndsIn J) {j : Junction n (ι→ℂ)} (hj : j ∈ C.edge q) :
    ∀ᶠ z in j.l,q = 0 → (j.after z).2 ∈ J := by
  by_cases he : q = 0
  · rw [he] at hj;exact (h j hj).mono fun _ hx _ => hx
  exact .of_forall fun _ he' => (he he').elim

theorem Inside.settle (h : C.Inside S D) (hc : D.Cleared J 0) (he : C.EndsIn J) :
    C.Inside S D.settle := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1,fun j hj => ?_,?_⟩
    · obtain ⟨K,hK,hk,hu⟩ := h.2.1 j hj
      refine ⟨K,hK,hk,?_⟩
      filter_upwards [he.terminal hj,hu] with x hx hu
      have hv : (D.next 0).Cleared J 0 := hc.next
      rwa [Tree.settle_center,hv.evaluates hx]
    rw [Tree.settle_center];exact ih h.2.2 hc.next

theorem Excludes.settle (h : C.Excludes D) (ht : C.panel.Fits K D) (hc : D.Cleared J 0)
    (he : C.EndsIn J) : C.panel.Fits K D.settle := by
  induction q with
  | zero => exact ⟨ht.legal.settle,C.fields_zero⟩
  | succ q ih =>
    refine ⟨ht.legal.settle,ht.root,fun j hj => ?_,fun t => ?_⟩
    · have hz := Tree.Crossing.trim (ht.checked.2.1 j hj) (h.1 j hj)
      have ha : q = 0 → ∀ᶠ u in j.l,(j.after u).2 ∈ J :=
        fun hq => (he.terminal hj).mono fun _ h => h hq
      refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
      exact ((Tree.crossing_iff _ _ _).mp hz d).mono
        ((Tree.crossingError_settle hc ha d).mono fun _ hh => (congrArg norm hh).le)
    rcases lt_trichotomy t 0 with hu|rfl|hu
    · rw [Tree.settle_off _ hu.ne,Tree.trim_next_neg _ hu]
      exact (Panels.Fits.zero (J:=K)).checked
    · rw [Tree.settle_center];exact (ih h.2 (ht.next 0) hc.next).checked
    rw [Tree.settle_off _ hu.ne',Tree.trim_next_pos _ hu]
    exact (ht.next t).checked

end Hilbert16.Flags.Layout.Register
