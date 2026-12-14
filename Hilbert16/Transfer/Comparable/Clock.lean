module

public import Hilbert16.Transfer.Comparable.View

@[expose] public section

/-! Affine clocks and their ratios as analytic monomial expressions. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace View
variable {r s j : Fin (n+1)} (P : L.View bg J r) {V : Set (Point n Y)}

include P in
lemma nonzero : r ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt P.dep)).ne'

lemma value_ne {x : Point n Y} (hx : P.Good x) (hs : L.dep s) (hv : s ≤ r) : x.1 s ≠ 0 := by
  rw [hx s hs hv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_eq (c : Fin (n+1) → ℝ) (i : Fin (n+1)) (x : Point n Y) :
    Catalogue.word i (exponent i c) x = Complex.exp (-(∑ j ∈ Finset.Iic i, (c j:ℂ)*x.1 j)) := by
  unfold Catalogue.word
  apply congrArg (fun a => Complex.exp (-a))
  refine Finset.sum_bij (fun u _ => down i.isLt u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
  · intro u _ v _ he
    have ht := congrArg Fin.val he
    simp only [down_val] at ht
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨u,hu⟩ := down_exists i.isLt (Finset.mem_Iic.mp hj)
    exact ⟨u,Finset.mem_univ _,hu⟩
  intro u _
  exact Complex.real_smul

structure Clock (P : L.View bg J r) where
  c : Fin (n+1) → ℝ
  a : Y → ℂ
  analytic : AnalyticOnNhd ℂ a J
  dep : ∀ j < r, c j ≠ 0 → L.dep j

namespace Clock
variable {P} (D : P.Clock) {ρ : ℝ}

def low (s : Fin (n+1)) (x : Point n Y) := (∑ j ∈ Finset.Iio s, (D.c j:ℂ)*x.1 j) + D.a x.2
def high (s : Fin (n+1)) (ρ : ℝ) (x : Point n Y) := (ρ:ℂ)*x.1 s + D.low s x

lemma split : D.low r = (fun x => D.a x.2) ∨
    ∃ s < r, D.c s ≠ 0 ∧ D.low r = D.high s (D.c s) := by
  let H := (Finset.Iio r).filter (fun j => D.c j ≠ 0)
  rcases H.eq_empty_or_nonempty with h|h
  · left
    funext x
    have hv : ∀ j ∈ Finset.Iio r, D.c j = 0 := by simpa [H,Finset.filter_eq_empty_iff] using h
    simp only [low,add_eq_right]
    exact Finset.sum_eq_zero fun j hj => by simp [hv j hj]
  let s := H.max' h
  obtain ⟨hs,hv⟩ := Finset.mem_filter.mp (H.max'_mem h)
  refine Or.inr ⟨s,Finset.mem_Iio.mp hs,hv,funext fun x => ?_⟩
  unfold high low
  rw [← add_assoc,← Finset.sum_insert (s := Finset.Iio s) (f := fun j => (D.c j:ℂ)*x.1 j) (by simp)]
  congr 1
  symm
  refine Finset.sum_subset (Finset.insert_subset hs (Finset.Iio_subset_Iio (Finset.mem_Iio.mp hs).le)) fun u hu he => ?_
  have hz : D.c u = 0 := by
    by_contra hh
    have hi := H.le_max' u (Finset.mem_filter.mpr ⟨hu,hh⟩)
    exact he (by simpa only [Finset.mem_insert,Finset.mem_Iio,← le_iff_eq_or_lt] using hi)
  simp [hz]

variable [l.NeBot]

lemma exponential (k : ℝ) : P.book.Reads J V (fun x => Complex.exp (-(k:ℂ)*D.low r x)) := by
  refine Catalogue.Reads.single (exponent (prev r) (k • D.c)) (H := fun x => Complex.exp (-(k:ℂ)*D.a x.1))
    (fun _ hy => (analyticAt_const.mul ((D.analytic _ hy).comp analyticAt_fst)).cexp) ?_
  intro x _
  rw [word_eq,← Moving.iio_prev P.nonzero,← Complex.exp_add]
  simp [Catalogue.args,low,mul_add,Finset.mul_sum,mul_assoc]

variable (h : ∀ x ∈ V, P.Good x) (hs : L.dep s) (hv : s ≤ r)
include h hs hv

lemma scaled : P.book.Plain J V (fun x => D.low s x/x.1 s) (fun _ => 0) := by
  have ht (j) (hj : j ∈ Finset.Iio s) :
      P.book.Plain J V (fun x => (D.c j:ℂ)*x.1 j/x.1 s) (fun _ => 0) := by
    by_cases he : D.c j = 0
    · simpa [he] using Catalogue.Plain.const (C := P.book) (J := J) (V := V) 0
    have hu := Finset.mem_Iio.mp hj
    have hg := P.ratio h hs hv (D.dep _ (hu.trans_le hv) he) hu
    simpa only [mul_div_assoc,mul_zero] using (Catalogue.Plain.const (D.c j:ℂ)).mul hg
  have ho := (Catalogue.Plain.ord D.analytic).mul (P.inverse h hs hv)
  simpa only [low,add_div,Finset.sum_div,← div_eq_mul_inv,mul_zero,add_zero] using (Catalogue.Plain.sum ht).add ho

lemma normalized : P.book.Plain J V (fun x => D.high s ρ x/x.1 s) (fun _ => ρ) := by
  refine ((Catalogue.Plain.const (ρ:ℂ)).add (D.scaled h hs hv)).congr ?_ (by simp)
  intro x hx
  simp [high,add_div,P.value_ne (h _ hx) hs hv]

lemma read : P.book.Reads J V (D.high s ρ) := by
  have ht := (Catalogue.Reads.plain (D.normalized (ρ := ρ) h hs hv)).mul (P.scale h hs hv)
  exact ht.congr fun x hx => div_mul_cancel₀ _ (P.value_ne (h _ hx) hs hv)

lemma reciprocal (hρ : ρ ≠ 0) : P.book.Plain J V (fun x => (D.high s ρ x)⁻¹) (fun _ => 0) := by
  have ht := (D.normalized (ρ := ρ) h hs hv).inv (by simp [hρ])
  refine (ht.mul (P.inverse h hs hv)).congr ?_ (by simp)
  intro x hx
  rw [inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (P.value_ne (h _ hx) hs hv),one_mul]

omit hs hv in
lemma slope (E : P.Clock) (hρ : ρ ≠ 0) :
    P.book.Plain J V (fun x => E.low r x / D.high r ρ x) (fun _ => 0) := by
  have ht := (D.normalized (ρ := ρ) h P.dep le_rfl).inv (by simp [hρ])
  refine ((E.scaled h P.dep le_rfl).mul ht).congr ?_ (by simp)
  intro x hx
  rw [← div_eq_mul_inv,div_div_div_cancel_right₀ (P.value_ne (h _ hx) P.dep le_rfl)]

end Clock
end View
end Hilbert16.Flags.Layout

