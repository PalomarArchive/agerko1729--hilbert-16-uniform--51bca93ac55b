module

public import Hilbert16.Transfer.Relative.Positive

@[expose] public section

/-! The increment at one scale has a strictly positive
shift. This allows an all-order Taylor expansion in the
relative change of the slope. -/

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

namespace SmallSlope
variable (P : SmallSlope V F) (D : V.Clock)

def increment (D : V.Clock) (v i : Fin (n+1)) (ρ : ℝ) := D.partialUnit v ρ i - D.partialUnit v ρ (prev i)

private lemma keep_mono (hk : k ≤ i) : D.keep v k ⊆ D.keep v i := by
  intro j hj
  obtain ⟨hj,hc,he⟩ := D.mem_keep.mp hj
  exact D.mem_keep.mpr ⟨hj,hc,Through.mono he hk⟩

lemma increment_positive (hv : L.dep v) (hr : v ≤ r) (ρ : ℝ) :
    (P.book i).Positive J (L.proper bg) (increment D v i ρ) := by
  let Q := P.book i
  let W := L.proper bg
  let U := D.keep v i \ D.keep v (prev i)
  have hk : prev i ≤ i := Nat.sub_le _ _
  have hS (j) (hj : j ∈ U) : Q.Positive J W (fun x => (D.c j:ℂ)*(x.1 j/x.1 v)) := by
    obtain ⟨hj,hk⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hj,hd,he⟩ := D.mem_keep.mp hj
    have hv' := D.dep _ (hj.trans_le hr) hd
    have hn : ¬Through (L.coeff v - L.coeff j) (prev i) := fun hh => hk (D.mem_keep.mpr ⟨hj,hd,hh⟩)
    have hp : 0 < head (exponent i (L.coeff v - L.coeff j)) := by rw [exponent_head]; exact Through.new_head he hn
    have ha : AnalyticOnNhd ℂ (fun y => (D.c j:ℂ)*Complex.exp (bg j y-bg v y)) J :=
      fun _ hy => analyticAt_const.mul ((V.analytic j _ hy).sub (V.analytic v _ hy)).cexp
    refine (Catalogue.Positive.monomial hp ha).congr fun x hx => ?_
    dsimp only
    rw [ratio_eq hx hv hv' he]; ring
  let B := fun (k : Fin (n+1)) (x : Point n Y) => if L.child v ≤ k then D.a x.2/x.1 v else 0
  have hb : Q.Positive J W (fun x => B i x-B (prev i) x) := by
    unfold B
    by_cases h : L.child v ≤ prev i
    · simp only [ite_eq_left h,ite_eq_left (h.trans hk),sub_self]; exact .zero
    simp only [ite_eq_right h,sub_zero]
    by_cases hj : L.child v ≤ i
    · simp only [ite_eq_left hj]
      have he : L.child v = i := le_antisymm hj (le_of_not_gt fun h' => h (le_prev h'))
      have hp : 0 < head (exponent i (L.coeff v)) := by rw [exponent_head,← he]; exact L.coeff_pos hv
      have ha : AnalyticOnNhd ℂ (fun y => D.a y*Complex.exp (-bg v y)) J :=
        fun _ hy => (D.analytic _ hy).mul (V.analytic v _ hy).neg.cexp
      refine (Catalogue.Positive.monomial hp ha).congr fun x hx => ?_
      dsimp only
      rw [div_eq_mul_inv,inv_eq hx hv hj]; ring
    simp only [ite_eq_right hj]; exact .zero
  refine ((Catalogue.Positive.sum hS).add hb).congr fun x _ => ?_
  simp only [increment,Pi.sub_apply,View.Clock.partialUnit]
  rw [← Finset.sum_sdiff (keep_mono D (v := v) hk)]
  unfold U B
  ring

end SmallSlope
end Hilbert16.Flags.Layout
