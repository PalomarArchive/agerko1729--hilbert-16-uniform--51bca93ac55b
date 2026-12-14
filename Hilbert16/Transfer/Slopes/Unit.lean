module

public import Hilbert16.Transfer.Slopes.Ratio

@[expose] public section

/-! Release the leading logarithmic gaps of an affine unit
one at a time. The indicator for each gap is constant. -/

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
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t v j : Fin (n+1)}


namespace View.Clock
variable (D : V.Clock)

def keep (v i : Fin (n+1)) :=
  (Finset.Iio v).filter (fun j => D.c j ≠ 0 ∧ ∃ u ≤ i, Head (L.coeff v-L.coeff j) u)

@[simp] lemma mem_keep :
    j ∈ D.keep v i ↔ j < v ∧ D.c j ≠ 0 ∧ ∃ u ≤ i, Head (L.coeff v-L.coeff j) u := by
  simp [keep]

def partialUnit (v : Fin (n+1)) (ρ : ℝ) (i : Fin (n+1)) (x : Point n Y) :=
  (ρ:ℂ) + ((∑ j ∈ D.keep v i,(D.c j:ℂ)*(x.1 j/x.1 v)) +
    if L.child v ≤ i then D.a x.2 / x.1 v else 0)

lemma complete [l.NeBot] (hv : L.dep v) (hr : v ≤ r) (hi : L.child v ≤ i) (ρ : ℝ)
    {x : Point n Y} (hx : x.1 v ≠ 0) : D.partialUnit v ρ i x = D.high v ρ x / x.1 v := by
  unfold partialUnit high low
  rw [ite_eq_left hi,add_div,mul_div_cancel_right₀ _ hx,add_div,Finset.sum_div]
  simp only [mul_div_assoc]
  congr 2
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
  have hj := Finset.mem_Iio.mp hj
  by_cases h : D.c j = 0
  · simp [h]
  obtain ⟨_,u,hu,he⟩ := L.head_difference hv (D.dep j (hj.trans_le hr) h) hj
  exact (hn (D.mem_keep.mpr ⟨hj,h,u,hu.trans hi,he⟩)).elim

end View.Clock

namespace SmallSlope
variable {P : SmallSlope V F} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hi : i < r)
  (hA : 0 < A) (hg : L.GapBuffer A)
include ht h hi hA hg

lemma Saturated.partialUnit {q : Fin (n+1)} (hq : q ≤ i) (D : V.Clock) (ρ : ℝ) (hv : L.dep v) (hs : P.s ≤ v) (hr : v ≤ r)
    (hf : Buffers A (L.coeff v)) :
    PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.eval ord (D.partialUnit v ρ q)) ρ := by
  let u := T.points 0 (T.annulus i)
  let b := T.breadth t
  let S := D.keep v q
  have ha (j) (hj : j ∈ S) : PhaseLimit u b ((fun _ => (D.c j:ℂ)) * (T.Z j/T.Z v)) 0 := by
    obtain ⟨hj,hc,k,hk,hc'⟩ := D.mem_keep.mp hj
    have he := h.phase_ratio (t := t) hA hc' (D.dep _ (hj.trans_le hr) hc) hv hg (hk.trans hq) (hi.trans_le (Fin.le_last _))
    simpa only [mul_zero] using (PhaseLimit.const (D.c j)).mul he
  have he := PhaseLimit.sum ha
  rw [Finset.sum_const_zero] at he
  let a := fun x : β × ℂ => if L.child v ≤ q then D.a (ord x)/T.Z v x else 0
  have hu : PhaseLimit u b a 0 := by
    unfold a
    by_cases hv' : L.child v ≤ q
    · simp only [ite_eq_left hv']
      obtain ⟨C,hC⟩ := D.bounded (s := i) h
      exact ht.inverse h hs hv (hv'.trans hq) hi hA hf (D.a ∘ ord) (hC.filter_mono (T.annulus_zone i 0))
    simp only [ite_eq_right hv']
    exact PhaseLimit.const 0
  have hh := (PhaseLimit.const ρ).add (he.add hu)
  simp only [add_zero] at hh
  refine hh.congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.div_apply]
  rfl

end SmallSlope
end Hilbert16.Flags.Layout
