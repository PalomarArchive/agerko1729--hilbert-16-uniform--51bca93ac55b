module

public import Hilbert16.Flags.RestrictTree

@[expose] public section

/-! A missing or vanishing pivot coefficient can be isolated with
the same finite left-hand budgets as a surviving coefficient. -/

noncomputable section
open Function Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} {J : Set Y} {D : Tree n Y q} {v : Exponent q}

structure Cleared (J : Set Y) (D : Tree n Y q) (v : Exponent q) : Prop where
  earlier : ∀ σ t, t < v → EqOn (D.sideArray σ t.toList) 0 J
  agrees : EqOn (D.sideArray false v.toList) (D.array v.toList) J

lemma null_of_exponents (h : ∀ σ (t : Exponent q), EqOn (D.sideArray σ t.toList) 0 J) : D.Null J := by
  intro w y hy σ
  by_cases hw : w.length = q
  · obtain ⟨t,rfl⟩ := exists_toList hw
    exact h σ t hy
  rw [sideArray_wrong σ hw]
  rfl

lemma Null.cleared (h : D.Null J) (v : Exponent q) : D.Cleared J v :=
  ⟨fun σ t _ _ hy => h t.toList _ hy σ,fun _ hy => (h _ _ hy false).trans (h _ _ hy true).symm⟩

lemma First.cleared {g : Y → ℂ} {d : ℕ} (h : First J D v g d) : D.Cleared J v :=
  ⟨fun σ => h.before_both σ,h.agrees⟩

lemma Cleared.mono {K : Set Y} (h : D.Cleared J v) (hk : K ⊆ J) : D.Cleared K v :=
  ⟨fun σ t ht _ hx => h.earlier σ t ht (hk hx),fun _ hx => h.agrees (hk hx)⟩

lemma Cleared.lower {u : Exponent q} (h : D.Cleared J v) (hu : u ≤ v) : D.Cleared J u := by
  rcases hu.eq_or_lt with rfl|hu
  · exact h
  exact ⟨fun σ t ht => h.earlier σ t (ht.trans hu),
    fun _ hx => (h.earlier false _ hu hx).trans (h.earlier true _ hu hx).symm⟩

lemma Cleared.below {D : Tree n Y (q+1)} {v : Exponent (q+1)}
    (h : Cleared J D v) {s : ℝ} (hs : s < head v) : (D.next s).Null J := by
  apply null_of_exponents
  intro σ t
  rw [← sideArray_next,← toList_cons]
  exact h.earlier σ _ (by rw [Exponent.lt_iff,head_cons]; exact .inl hs)

lemma Cleared.next {D : Tree n Y (q+1)} {v : Exponent (q+1)}
    (h : Cleared J D v) : Cleared J (D.next (head v)) (tail v) := by
  constructor
  · intro σ t ht
    rw [← sideArray_next,← toList_cons]
    exact h.earlier σ _ (by rw [Exponent.lt_iff,head_cons,tail_cons]; exact .inr ⟨rfl,ht⟩)
  have he := h.agrees
  rwa [toList_succ,sideArray_next,array_next] at he

theorem Cleared.first (h : Cleared J D v) : ∃ d, First J D v (D.array v.toList) d := by
  induction D with
  | pair F =>
    rw [Subsingleton.elim v 0]
    exact ⟨0,.pair _ h.agrees⟩
  | step F S W ih =>
    obtain ⟨d,hd⟩ := ih (head v) h.next
    rw [toList_succ,array_next]
    refine ⟨3*(budget S (head v)).card+1+d,?_⟩
    nth_rw 1 [← cons_head_tail v]
    exact .step (fun _ ht => h.below ht) hd

@[simp] lemma plus_array (D E : Tree n Y q) (w : List ℝ) :
    (D.plus E).array w = D.array w + E.array w := by simp [plus,sum_array]

@[simp] lemma plus_sideArray (D E : Tree n Y q) (σ : Bool) (w : List ℝ) :
    (D.plus E).sideArray σ w = D.sideArray σ w + E.sideArray σ w := by simp [plus,sum_sideArray]

def eraseAt (D : Tree n Y q) (h : q ≤ n+1) (v : Exponent q) :=
  D.plus (atom h v (-(D.array v.toList)))

@[simp] lemma eraseAt_coeff (h : q ≤ n+1) : (D.eraseAt h v).array v.toList = 0 := by
  simp [eraseAt,atom_array]

theorem Cleared.erase (hh : Cleared J D v) (h : q ≤ n+1) : Cleared J (D.eraseAt h v) v := by
  constructor
  · intro σ t ht
    simpa [eraseAt,atom_sideArray,ht.ne] using hh.earlier σ t ht
  rw [eraseAt_coeff]
  intro y hy
  simp [eraseAt,atom_sideArray,hh.agrees hy]

theorem Cleared.erased_first (hh : Cleared J D v) (h : q ≤ n+1) : ∃ d, First J (D.eraseAt h v) v 0 d := by
  simpa only [eraseAt_coeff] using (hh.erase h).first

end Hilbert16.Transfer.Tree
