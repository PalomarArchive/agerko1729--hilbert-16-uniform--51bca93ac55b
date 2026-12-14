module

public import Hilbert16.Transfer.Relative.Pool

@[expose] public section

/-! Inverses and quotients of scales as ordinary analytic
factors times individual positive monomials. -/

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
variable (P : SmallSlope V F) {x : Point n Y}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma inv_eq (hx : x ∈ L.proper bg) (hv : L.dep v) (hc : L.child v ≤ i) :
    (x.1 v)⁻¹ = Catalogue.word i (exponent i (L.coeff v)) x * Complex.exp (-bg v x.2) := by
  rw [word_full (fun _ h => (L.coeff_le_child h).trans hc),hx _ hv,← Complex.exp_add,← Complex.exp_neg]
  congr 1
  ring

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma ratio_eq (hx : x ∈ L.proper bg) (hv : L.dep v) (hj : L.dep j) (hc : Through (L.coeff v-L.coeff j) i) :
    x.1 j/x.1 v = Catalogue.word i (exponent i (L.coeff v-L.coeff j)) x * Complex.exp (bg j x.2 - bg v x.2) := by
  rw [word_full hc.support,hx _ hv,hx _ hj,← Complex.exp_add,← Complex.exp_sub]
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]
  congr 1
  ring

lemma inv_plain (hv : L.dep v) (hc : L.child v ≤ i) :
    (P.book i).Plain J (L.proper bg) (fun x => (x.1 v)⁻¹) (fun _ => 0) := by
  let s : Slot P.vectors i := ⟨.inl (.inl v),L.child v,hc,L.head_child hv⟩
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (-bg v y)) J := fun _ hy => (V.analytic v _ hy).neg.cexp
  refine ((Catalogue.Plain.coord (V := L.proper bg) (C := P.book i) s).mul (.ord ht)).congr ?_ (by simp)
  exact fun _ hx => (inv_eq hx hv hc).symm

lemma ratio_plain (hv : L.dep v) (hj : L.dep j) (hc : Through (L.coeff v-L.coeff j) i) :
    (P.book i).Plain J (L.proper bg) (fun x => x.1 j / x.1 v) (fun _ => 0) := by
  let s : Slot P.vectors i := ⟨.inl (.inr (v,j)),hc⟩
  have ht : AnalyticOnNhd ℂ (fun y => Complex.exp (bg j y-bg v y)) J :=
    fun _ hy => ((V.analytic j _ hy).sub (V.analytic v _ hy)).cexp
  refine ((Catalogue.Plain.coord (V := L.proper bg) (C := P.book i) s).mul (.ord ht)).congr ?_ (by simp)
  exact fun _ hx => (ratio_eq hx hv hj hc).symm

lemma partial_plain (D : V.Clock) (ρ : ℝ) (hv : L.dep v) (hr : v ≤ r) (hk : k ≤ i) :
    (P.book i).Plain J (L.proper bg) (D.partialUnit v ρ k) (fun _ => ρ) := by
  have ht (j) (hj : j ∈ D.keep v k) : (P.book i).Plain J (L.proper bg) (fun x => (D.c j:ℂ)*(x.1 j/x.1 v)) (fun _ => 0) := by
    obtain ⟨hj,hc,hh⟩ := D.mem_keep.mp hj
    simpa only [mul_zero] using (Catalogue.Plain.const (D.c j)).mul
      (P.ratio_plain hv (D.dep _ (hj.trans_le hr) hc) (Through.mono hh hk))
  have hu : (P.book i).Plain J (L.proper bg) (fun x => if L.child v ≤ k then D.a x.2/x.1 v else 0) (fun _ => 0) := by
    by_cases hc : L.child v ≤ k
    · simp only [ite_eq_left hc,div_eq_mul_inv]
      simpa only [mul_zero] using (Catalogue.Plain.ord D.analytic).mul (P.inv_plain hv (hc.trans hk))
    simp only [ite_eq_right hc]; exact .const _
  exact
    ((Catalogue.Plain.const (ρ:ℂ)).add ((Catalogue.Plain.sum ht).add hu)).congr (fun _ _ => rfl) (by simp)

lemma unit_plain (hk : k ≤ i) :
    (P.book i).Plain J (L.proper bg) (P.unitAt k) (fun _ => (P.σ/P.ρ:ℝ)) := by
  have ht := P.partial_plain P.E P.σ P.dep P.lt.le hk
  have hu := P.partial_plain P.D P.ρ V.dep le_rfl hk
  exact (ht.mul (hu.inv (by simp [P.rate.ne']))).congr (fun _ _ => rfl) (by simp [div_eq_mul_inv])

lemma slope_plain (ht : P.Saturated t) (hc : L.child t ≤ i) (hk : k ≤ i) :
    (P.book i).Plain J (L.proper bg) (P.slopeAt t k) (fun _ => 0) := by
  have he : AnalyticOnNhd ℂ (fun y => Complex.exp (P.shift t y)) J := fun _ hy => (P.shift_hol t _ hy).cexp
  exact (((P.unit_plain hk).mul (.ord he)).mul (P.inv_plain ht.dep hc)).congr (fun _ _ => rfl) (by simp)

end SmallSlope
end Hilbert16.Flags.Layout
