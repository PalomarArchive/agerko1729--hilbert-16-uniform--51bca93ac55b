module

public import Hilbert16.Transfer.Root.Bias
public import Hilbert16.Transfer.Sector.TaylorLog

@[expose] public section

/-! Expansion by exponential charge of the contour root endpoint.
All prefactors use the same ordinary neighbourhood and cutoff. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}


def loadG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) :=
  Complex.exp (bias F e κ x up-bias F e κ x (!up))*spot F e κ x (!up) (a/(F.D.r:ℂ))
def coeffG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*Transfer.Sector.LogCircle.integral (Transfer.Sector.LogCircle.term
    (spot F e κ x up) (loadG F up e κ x a) j)
def trG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) (k : ℕ) :=
  ∑ j∈Finset.range (k+1),Complex.exp (-L x.2.2)^j * coeffG F up e κ x a j
def reserveG (F : Source U p f) := 2*Real.exp (2*boundG F)

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

theorem near (out : Bool) : Transfer.Sector.LogCircle.Near (spot F e κ x out) :=
  ⟨fun _ hz => H.spot_hol out (by linarith),fun _ hz => (H.deviation out hz).trans (by norm_num)⟩

theorem loaded (ha : ‖a‖ ≤ R) : ‖loadG F up e κ x a‖ ≤ reserveG F := by
  have hu := H.scaled ha
  have hb := H.deviation (!up) hu
  have he : ‖spot F e κ x (!up) (a/(F.D.r:ℂ))‖ ≤ 2 :=
    by linarith [norm_sub_norm_le (spot F e κ x (!up) (a/(F.D.r:ℂ))) (a/(F.D.r:ℂ))]
  have ht := norm_sub_le (bias F e κ x up) (bias F e κ x (!up))
  have hp : (bias F e κ x up-bias F e κ x (!up)).re ≤ 2*boundG F :=
    (Complex.re_le_norm _).trans (by linarith [H.bias_le up,H.bias_le (!up)])
  rw [loadG,norm_mul,Complex.norm_exp,reserveG,mul_comm 2]
  exact mul_le_mul (Real.exp_le_exp.mpr hp) he (norm_nonneg _) (Real.exp_pos _).le

theorem expansion (h : (G C E up f R).Safe (x,a)) (ha : ‖a‖ ≤ R)
    (hr : R ≤ F.D.r/8) (hd : Real.exp (-(L x.2.2).re)*reserveG F ≤ 1/6) (k : ℕ) :
    ‖(G C E up f R).finish (x,a)-trG F up e κ x a k‖ ≤
      F.D.r*(2*marginG U.s κ ‖Q x.2.2‖ + (3*(Real.exp (-(L x.2.2).re)*reserveG F))^(k+1)) := by
  let z := (G C E up f R).finish (x,a)
  let y := z/(F.D.r:ℂ)
  let u := Complex.exp (-L x.2.2)
  let b := loadG F up e κ x a
  let g := spot F e κ x up
  let W := ∑ j∈Finset.range (k+1),u^j*Transfer.Sector.LogCircle.integral (Transfer.Sector.LogCircle.term g b j)
  have ht : ‖u*b‖ ≤ Real.exp (-(L x.2.2).re)*reserveG F := by
    rw [norm_mul,show ‖u‖=Real.exp (-(L x.2.2).re) by simp [u,Complex.norm_exp]]
    exact mul_le_mul_of_nonneg_left (H.loaded ha) (Real.exp_pos _).le
  have hv : ‖y‖ ≤ 1/8 := by
    have hz : ‖z‖ < R := h.bound
    unfold y; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos,div_le_iff₀ F.D.pos]
    linarith
  have he : ‖g y-u*b‖ ≤ marginG U.s κ ‖Q x.2.2‖ := by
    unfold b loadG; rw [← mul_assoc]; exact H.endpoint h
  have hp := ((H.near up).recovery hv (ht.trans hd)).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hq := (H.near up).cut k (ht.trans hd)
  have hn : ‖y-W‖ ≤ 2*marginG U.s κ ‖Q x.2.2‖ + (3*(Real.exp (-(L x.2.2).re)*reserveG F))^(k+1) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Transfer.Sector.LogCircle.solve g (u*b)) _).trans
      (add_le_add hp (hq.trans (by gcongr)))
  have hw : (F.D.r:ℂ)*W=trG F up e κ x a k := by
    unfold W trG coeffG g u b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have h₀ : (F.D.r:ℂ)*y=z := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  change ‖z-_‖ ≤ _
  rw [← h₀,← hw,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos]
  exact mul_le_mul_of_nonneg_left hn F.D.pos.le

end Regular
end Hilbert16.Interior.Contour
