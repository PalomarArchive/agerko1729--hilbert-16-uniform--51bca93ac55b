module

public import Hilbert16.Transfer.Clusters.Pivot

@[expose] public section

/-! Comparable slopes give a locally finite set of limiting
charges with linearly bounded variations. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

structure Rates (A : ℝ) where
  S : AddSubmonoid Charge
  K : ℝ
  pos : 0 < A
  one : 1 ≤ K
  curve : ∀ a ∈ S, |a.2| ≤ K*a.1
  finite : ∀ H : ℝ, {a ∈ S | a.1 ≤ H}.Finite

lemma finite_words {S : Set I} (hS : S.Finite) (n : ℕ) :
    {w : List I | w.length ≤ n ∧ ∀ i ∈ w, i ∈ S}.Finite := by
  induction n with
  | zero => exact (finite_singleton []).subset (by intro w hw; simpa using hw.1)
  | succ n ih =>
    apply ((hS.image2 List.cons ih).insert []).subset
    rintro (_|⟨i,w⟩) ⟨hn,h⟩
    · simp
    exact Or.inr ⟨i,h _ (by simp),w,⟨by simpa using hn,fun j hj => h _ (by simp [hj])⟩,rfl⟩

namespace Rates
variable {A : ℝ} (R : Rates A)

lemma kpos : 0 < R.K := zero_lt_one.trans_le R.one

lemma nonneg (ha : a ∈ R.S) : 0 ≤ a.1 :=
  (mul_nonneg_iff_of_pos_left R.kpos).mp ((abs_nonneg _).trans (R.curve a ha))

structure Legal (l : List Charge) : Prop where
  mem : ∀ a ∈ l, a ∈ R.S
  spread : ∀ a k, (a::k).Subperm l → ∃ u ∈ a::k, 2*A*k.length ≤ u.1
  nonempty : l ≠ []

variable {R}

lemma legal_word {L : Letters I} (h : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    R.Legal (L.costs w) := by
  refine ⟨h.costs w,fun a k hk => ?_,List.cons_ne_nil _ _⟩
  obtain ⟨u,hu,hv⟩ := hp.spread w a k hk
  change 2*A*k.length ≤ (value u 0).re at hv
  exact ⟨u,hu,by simpa [value] using hv⟩

lemma Legal.restrict (h : R.Legal l) (hk : k.Subperm l) (h' : k ≠ []) : R.Legal k :=
  ⟨fun a ha => h.mem a (hk.subset ha),fun a r hr => h.spread a r (hr.trans hk),h'⟩

lemma Legal.left (h : R.Legal l) (p : Pivot l) : R.Legal (p.low::p.tail) :=
  h.restrict p.left (List.cons_ne_nil _ _)

lemma Legal.right (h : R.Legal l) (p : Pivot l) : R.Legal (p.high::p.tail) :=
  h.restrict p.right (List.cons_ne_nil _ _)

lemma Legal.high (h : R.Legal l) (p : Pivot l) : 2*A*((p.tail.length:ℝ)+1) ≤ p.high.1 := by
  obtain ⟨u,hu,hv⟩ := h.spread _ _ p.perm.symm.subperm
  simpa using hv.trans (p.max _ (p.perm.mem_iff.mpr hu))

def key (l : List Charge) := (l.headD 0).1
def order (l : List Charge) := l.length-1

lemma same (h : Flat l) (ha : a ∈ l) : a.1 = key l := by
  cases l with
  | nil => simp at ha
  | cons b k => exact h _ ha b List.mem_cons_self

lemma Legal.key (h : R.Legal l) : ∃ a ∈ l, a.1 = key l := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons b k => exact ⟨b,List.mem_cons_self,rfl⟩

lemma Legal.bound (h : R.Legal l) (hf : Flat l) : 2*A*order l ≤ Rates.key l := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons b k =>
    obtain ⟨u,hu,hv⟩ := h.spread _ _ (.refl _)
    exact hv.trans_eq (same hf hu)

variable (R)
def leaves (H : ℝ) := {l : List Charge | R.Legal l ∧ Flat l ∧ key l ≤ H}

theorem finite_leaves (H : ℝ) : (R.leaves H).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (H/(2*A))
  refine (finite_words (R.finite H) (n+1)).subset fun w hw => ?_
  obtain ⟨hl,hf,hk⟩ := hw
  have h := (hl.bound hf).trans hk
  have hp := R.pos
  have he : (order w:ℝ) < n := (lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr (by linarith)) hn)
  have ht : order w < n := Nat.cast_lt.mp he
  exact ⟨by unfold order at ht; omega,fun i hi => ⟨hl.mem i hi,(same hf hi).le.trans hk⟩⟩

def cut (H : ℝ) := (R.finite_leaves H).toFinset

@[simp] lemma mem_cut (H : ℝ) (u) : u ∈ R.cut H ↔ R.Legal u ∧ Flat u ∧ key u ≤ H := Set.Finite.mem_toFinset _

end Rates
end Hilbert16.Transfer.Cluster

