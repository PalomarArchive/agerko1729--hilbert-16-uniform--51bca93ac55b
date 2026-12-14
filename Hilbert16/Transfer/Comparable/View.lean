module

public import Hilbert16.Transfer.Comparable.Plain

@[expose] public section

/-! One catalogue for all ratios of dependent scales
at or below the principal clock. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

structure View (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (r : Fin (n+1)) : Prop where
  dep : L.dep r
  analytic : ∀ j, AnalyticOnNhd ℂ (bg j) J

namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}

def Level (_P : L.View bg J r) := {s : Fin (n+1) // L.dep s ∧ s ≤ r}
abbrev Slots := P.Level × Fin (n+1)
instance : Fintype P.Level := inferInstanceAs (Fintype {s : Fin (n+1) // L.dep s ∧ s ≤ r})

def freq (_P : L.View bg J r) (s : Fin (n+1)) := exponent (prev r) (L.coeff s)
def move (p : P.Slots) :=
  if p.2 < p.1.val ∧ L.dep p.2 then P.freq p.1.val - P.freq p.2 else P.freq p.1.val

lemma pos [l.NeBot] (p : P.Slots) : 0 < P.move p := by
  obtain ⟨⟨s,hs,hv⟩,j⟩ := p
  have hv' := le_prev ((L.child_lt hs).trans_le hv)
  unfold move
  split
  next h =>
    obtain ⟨_,k,hk,hd⟩ := L.head_difference hs h.2 h.1
    exact exponent_pos (hk.trans hv') hd
  exact exponent_pos hv' (L.head_child hs)

def book [l.NeBot] : Catalogue (prev r) P.Slots := ⟨P.move,P.pos⟩

def Good (x : Point n Y) := ∀ s, L.dep s → s ≤ r →
  x.1 s = Catalogue.word (prev r) (-P.freq s) x * Complex.exp (bg s x.2)

variable {β : Type} {m : Filter β} {T : L.Moving m A B U p} {ord : β × ℂ → Y}

lemma good [m.NeBot] (h : T.Inputs bg J K ord) :
    ∀ᶠ x in T.points 0 (T.zone r), P.Good (T.point ord x) := by
  filter_upwards [h.background.filter_mono (T.zone_le (Fin.zero_le r) 0)] with x hx s hs hv
  change T.Z s x = Complex.exp (-charge (T.stack (prev r).isLt) (exponent (prev r) (-L.coeff s)) x) *
    Complex.exp (bg s (ord x))
  rw [T.charge_eq,T.child_eq hs (le_prev ((L.child_lt hs).trans_le hv)),hx _ hs,← Complex.exp_add]
  simp [Moving.layer]

variable [l.NeBot] (h : ∀ x ∈ V, P.Good x)
include h

lemma scale (hs : L.dep s) (hv : s ≤ r) : P.book.Reads J V (fun x => x.1 s) :=
  Catalogue.Reads.single (-P.freq s) (H := fun x => Complex.exp (bg s x.1))
    (fun _ hy => ((P.analytic s _ hy).comp analyticAt_fst).cexp) (fun x hx => h x hx s hs hv)

lemma inverse (hs : L.dep s) (hv : s ≤ r) :
    P.book.Plain J V (fun x => (x.1 s)⁻¹) (fun _ => 0) := by
  let u : P.Slots := (⟨s,hs,hv⟩,s)
  have he : P.book.step u = P.freq s := by simp [book,move,u]
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (-bg s y)) J := fun _ hy => (P.analytic s _ hy).neg.cexp
  refine ((Catalogue.Plain.coord (V := V) (C := P.book) u).mul (.ord ht)).congr ?_ (by simp)
  intro x hx

  rw [he,h _ hx s hs hv]
  simp [Catalogue.word,Complex.exp_neg,mul_comm]

set_option maxHeartbeats 800000 in
lemma ratio (hs : L.dep s) (hv : s ≤ r) (hj : L.dep j) (hl : j < s) :
    P.book.Plain J V (fun x => x.1 j / x.1 s) (fun _ => 0) := by
  let u : P.Slots := (⟨s,hs,hv⟩,j)
  have he : P.book.step u = P.freq s - P.freq j := by simp [book,move,u,hj,hl]
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (bg j y - bg s y)) J :=
    fun _ hy => ((P.analytic j _ hy).sub (P.analytic s _ hy)).cexp
  refine ((Catalogue.Plain.coord (V := V) (C := P.book) u).mul (.ord ht)).congr ?_ (by simp)
  intro x hx

  rw [he,h _ hx s hs hv,h _ hx j hj (hl.le.trans hv),Complex.exp_sub]
  simp [Catalogue.word,div_eq_mul_inv]
  ring

end View
end Hilbert16.Flags.Layout

