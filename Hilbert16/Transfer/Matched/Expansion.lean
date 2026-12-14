module

public import Hilbert16.Transfer.Matched.Drift
public import Hilbert16.Transfer.Annulus.Endpoint

@[expose] public section

/-! Finite exponential-charge approximation of the modified root solution. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

theorem matched (D : WindowG F κ) (h : (G C E up f R).Safe (x,a)) (ha : ‖a‖ ≤ R)
    (hr : R ≤ F.D.r/8) (hd : Real.exp (-(L x.2.2).re)*(2*Real.exp (upperG F)) ≤ 1/6) (k : ℕ) :
    ‖(G C E up f R).finish (x,a)-mtrG F up e κ x a k‖ ≤
      F.D.r*(2*(marginG U.s κ ‖Q x.2.2‖ + (1+5*Real.exp (upperG F))*totalG F κ) + (3*(Real.exp (-(L x.2.2).re)*(2*Real.exp (upperG F))))^(k+1)) := by
  let z := (G C E up f R).finish (x,a)
  let y := z/(F.D.r:ℂ)
  let u := Complex.exp (-L x.2.2)
  let b := mloadG F up e κ x a
  let g := mspot F e κ x up
  let W := ∑ j∈Finset.range (k+1),u^j*Transfer.Sector.LogCircle.integral (Transfer.Sector.LogCircle.term g b j)
  have ht : ‖u*b‖ ≤ Real.exp (-(L x.2.2).re)*(2*Real.exp (upperG F)) := by
    rw [norm_mul,show ‖u‖=Real.exp (-(L x.2.2).re) by simp [u,Complex.norm_exp]]
    exact mul_le_mul_of_nonneg_left (H.size_load D ha) (Real.exp_pos _).le
  have hv : ‖y‖ ≤ 1/8 := by
    have hz : ‖z‖ < R := h.bound
    unfold y; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos,div_le_iff₀ F.D.pos]
    linarith
  have he : ‖g y-u*b‖ ≤ (marginG U.s κ ‖Q x.2.2‖ + (1+5*Real.exp (upperG F))*totalG F κ) := by
    have hx : ‖spot F e κ x up y-u*loadG F up e κ x a‖ ≤ marginG U.s κ ‖Q x.2.2‖ := by
      unfold loadG; rw [← mul_assoc]; exact H.endpoint h
    have hu : ‖u‖ ≤ 1 := by simp [u,Complex.norm_exp,H.track.length_pos.le]
    have hy : ‖u*loadG F up e κ x a-u*b‖ ≤ 5*Real.exp (upperG F)*totalG F κ := by
      rw [← mul_sub,norm_mul,norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (H.match_load D ha)
    have hc := H.match_spot D up (z:=y) (hv.trans (by norm_num))
    exact (Added.via hc (Added.via hx hy)).trans_eq (by ring)
  have hp := ((H.mnear D up).recovery hv (ht.trans hd)).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hq := (H.mnear D up).cut k (ht.trans hd)
  have hn : ‖y-W‖ ≤ 2*(marginG U.s κ ‖Q x.2.2‖ + (1+5*Real.exp (upperG F))*totalG F κ) + (3*(Real.exp (-(L x.2.2).re)*(2*Real.exp (upperG F))))^(k+1) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Transfer.Sector.LogCircle.solve g (u*b)) _).trans
      (add_le_add hp (hq.trans (by gcongr)))
  have hw : (F.D.r:ℂ)*W=mtrG F up e κ x a k := by
    unfold W mtrG mcoeffG g u b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have h₀ : (F.D.r:ℂ)*y=z := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  change ‖z-_‖ ≤ _
  rw [← h₀,← hw,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos]
  exact mul_le_mul_of_nonneg_left hn F.D.pos.le

end Regular
end Hilbert16.Interior.Contour

