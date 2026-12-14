module

public import Hilbert16.Transfer.Relative.Piece

@[expose] public section

/-! A fixed finite catalogue for all partially released
units and the damping exponential. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable {t v j : Fin (n+1)}

open Exponent
variable {S : Type} [Fintype S] {k : Fin (n+1)} {d : Fin (n+1) → ℝ}


def Through (d : Fin (n+1) → ℝ) (i : Fin (n+1)) := ∃ j ≤ i, Head d j

lemma Through.mono (h : Through d i) (hi : i ≤ j) : Through d j :=
  ⟨h.choose,h.choose_spec.1.trans hi,h.choose_spec.2⟩

lemma Through.support (h : Through d i) (j) (hj : d j ≠ 0) : j ≤ i :=
  le_of_not_gt fun ht => hj (h.choose_spec.2.2 j (h.choose_spec.1.trans_lt ht))

lemma Through.new_head (h : Through d i) (he : ¬Through d (prev i)) : 0 < d i := by
  obtain ⟨j,hj,h⟩ := h
  rcases hj.eq_or_lt with rfl|hj
  · exact h.1
  exact (he ⟨j,le_prev hj,h⟩).elim

lemma exponent_head (i : Fin (n+1)) (d : Fin (n+1) → ℝ) : head (exponent i d) = d i := by
  change d (down _ 0) = d i
  rw [down_zero]; rfl

def proper (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) : Set (Point n Y) :=
  {x | ∀ j, L.dep j → x.1 j = Complex.exp (∑ k, (L.coeff j k:ℂ)*x.1 k + bg j x.2)}

omit [m.NeBot] in
lemma Moving.Inputs.proper (h : T.Inputs bg J K ord) : ∀ᶠ x in T.points 0 (T.zone 0), T.point ord x ∈ L.proper bg := by
  filter_upwards [h.background] with x hx j hj
  change Complex.exp (T.logScale j x) = Complex.exp (T.layer (L.coeff j) Finset.univ x + bg j (ord x))
  rw [T.log_rewrite hj,hx _ hj]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_full (h : ∀ j, d j ≠ 0 → j ≤ i) (x : Point n Y) :
    Catalogue.word i (exponent i d) x = Complex.exp (-(∑ j,(d j:ℂ)*x.1 j)) := by
  rw [View.word_eq]
  refine congrArg (fun z : ℂ => Complex.exp (-z)) (Finset.sum_subset (Finset.subset_univ _) ?_)
  intro j _ hj
  have he : d j = 0 := by_contra fun hz => hj (Finset.mem_Iic.mpr (h j hz))
  simp [he]

def Slot (g : S → Fin (n+1) → ℝ) (i : Fin (n+1)) := {s // Through (g s) i}
instance {g : S → Fin (n+1) → ℝ} : Fintype (Slot g i) := inferInstanceAs (Fintype {s // Through (g s) i})

def pool (g : S → Fin (n+1) → ℝ) (i : Fin (n+1)) : Catalogue i (Slot g i) where
  step p := exponent i (g p.val)
  pos p := exponent_pos p.2.choose_spec.1 p.2.choose_spec.2

omit [Fintype S] in
lemma pool_buffer {g : S → Fin (n+1) → ℝ} (hb : ∀ j, Buffers A (g j)) (i) (p : Slot g i) :
    Buffers A (extend i.isLt ((pool g i).step p)) := by
  change Buffers A (extend i.isLt (exponent i (g p.val)))
  rw [extend_exponent p.2.support]
  exact hb _

namespace SmallSlope
variable (P : SmallSlope V F)

def vector (k : Fin (n+1)) := if k=P.s then P.R.ω*P.σ else if k<P.s then P.R.ω*P.E.c k else 0

lemma vector_head : Head P.vector P.s := by
  refine ⟨by simp [vector,P.R.pos,P.slow],?_⟩
  exact fun _ hj => by simp [vector,hj.ne',not_lt.mpr hj.le]

def vectors : (Fin (n+1) ⊕ (Fin (n+1) × Fin (n+1))) ⊕ Bool → Fin (n+1) → ℝ
  | .inl (.inl j) => L.coeff j
  | .inl (.inr (v,j)) => L.coeff v-L.coeff j
  | .inr false => P.vector
  | .inr true => P.vector - (2:ℝ) • L.coeff P.s

def book (i) := pool P.vectors i
def SafeBook (A) := P.Prepared A ∧ Buffers A P.vector ∧ Buffers A (P.vector - (2:ℝ) • L.coeff P.s)

lemma safeBook : ∀ᶠ A in atTop, P.SafeBook A := P.prepared.and ((eventually_buffers _).and (eventually_buffers _))

lemma book_safe (hs : P.SafeBook A) (i) (p : Slot P.vectors i) :
    Buffers A (extend i.isLt ((P.book i).step p)) := by
  refine pool_buffer ?_ i p
  rintro ((j|⟨v,j⟩)|u)
  · exact hs.1.2.2 j
  · exact hs.1.2.1 v j
  cases u
  · exact hs.2.1
  exact hs.2.2

end SmallSlope
end Hilbert16.Flags.Layout
