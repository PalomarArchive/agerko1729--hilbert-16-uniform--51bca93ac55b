module

public import Hilbert16.Transfer.Matched.Annulus

@[expose] public section

/-! Stability of the annular endpoint equation under common jet replacement. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}
open Transfer.Sector.LogCircle

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T

theorem mstable (out : Bool) (k : ℕ) (hk : ∀ j≤k,8 ≤ (F.scene.rows true j).pitch*κ)
    (he : ∀ j≤k,price F j κ ≤ 1/200) : Series.Stable (mterm F e κ x out) k (ceiling F k+1) := by
  refine ⟨fun j _ _ hz => T.mterm_hol out j (by linarith),fun j hj z hz => ?_,fun z hz => ?_⟩
  · have h₁ := (T.stable out k).bound j hj z hz
    have h₂ := (T.match_term out j (hk j hj) (z:=z) (by linarith)).trans (he j hj)
    linarith [norm_sub_norm_le (mterm F e κ x out j z) (Added.term F e κ x out j z)]
  have ht := T.match_term out 0 (hk 0 (Nat.zero_le k)) (z:=z) (by linarith)
  linarith [via ht (T.sharper out hz),he 0 (Nat.zero_le k)]

lemma match_profile (out : Bool) (k : ℕ) (hk : ∀ j≤k,8 ≤ (F.scene.rows true j).pitch*κ)
    (hx : ‖factor U.G x.2.2‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖Series.readings (mterm F e κ x out) k (factor U.G x.2.2) z - profile F e κ x out k z‖ ≤ total F k κ := by
  unfold Series.readings Series.eval profile total
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
  rw [← mul_sub,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (T.match_term out j (hk j (by have := Finset.mem_range.mp hj; omega)) (by linarith))

theorem matched (h : (H C S E β f R).Safe (x,a)) (ha : ‖a‖ ≤ R)
    (hr : R ≤ F.D.r/8) (k : ℕ) (hk : ∀ j≤k,8 ≤ (F.scene.rows true j).pitch*κ)
    (he : ∀ j≤k,price F j κ ≤ 1/200)
    (hx : ‖factor U.G x.2.2‖ ≤ 1) (hs : k*(ceiling F k+1)*‖factor U.G x.2.2‖ ≤ 1/100) :
    ‖(H C S E β f R).finish (x,a)-mtrH F e κ x a k‖ ≤ F.D.r *
      (2*(marginH F e κ x k+2*total F k κ) + (1/2)*Series.size k (10*(ceiling F k+1))*‖factor U.G x.2.2‖^(k+1)) := by
  let z := (H C S E β f R).finish (x,a)
  let y := z/(F.D.r:ℂ)
  let b := a/(F.D.r:ℂ)
  let r := factor U.G x.2.2
  let W := Series.eval (Series.solution (mterm F e κ x true) (mterm F e κ x false) b) k r
  have hv := (T.mstable true k hk he).recovery (T.mstable false k hk he) (eighth F (ha.trans hr))
    (by linarith [ceiling_one F k]) hx hs (eighth F (h.bound.le.trans hr))
  have hh := T.match_profile true k hk hx (T.scaled h.bound.le)
  have hu := T.match_profile false k hk hx (T.scaled ha)
  rw [norm_sub_rev] at hu
  have hp := via hh (via (T.endpoint h k) hu)
  have hm : ‖Series.readings (mterm F e κ x true) k r y - Series.readings (mterm F e κ x false) k r b‖ ≤
      marginH F e κ x k+2*total F k κ := hp.trans_eq (by ring)
  have hn : ‖y-W‖ ≤ 2*(marginH F e κ x k+2*total F k κ) + (1/2)*Series.size k (10*(ceiling F k+1))*‖r‖^(k+1) :=
    hv.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm (by norm_num)) _)
  have hw : (F.D.r:ℂ)*W=mtrH F e κ x a k := by
    unfold W Series.eval mtrH mcoeffH msolH b r factor
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_pow]; ring)
  have h₀ : (F.D.r:ℂ)*y=z := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  change ‖z-_‖ ≤ _
  rw [← h₀,← hw,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos]
  exact mul_le_mul_of_nonneg_left hn F.D.pos.le

end Regular
end Hilbert16.Interior.Contour.Added

