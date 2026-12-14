module

public import Hilbert16.Transfer.Annulus.Endpoint
public import Hilbert16.Transfer.Sector.StableSolve

@[expose] public section

/-! Sectorial expansion of the holomorphic annular transfer.
Both the word scale and the analytic domain are independent
of the order. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}
open Transfer.Sector.LogCircle

def ceiling (F : Source U p f) (k : ℕ) := 1+∑ j∈Finset.range (k+1),reserve F j
lemma ceiling_one (F : Source U p f) (k : ℕ) : 1 ≤ ceiling F k :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (reserve_pos F j).le))

def coeffH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*scalar U.G x.2.2^j *
    Series.solution (Added.term F e κ x true) (Added.term F e κ x false) (a/(F.D.r:ℂ)) j

def trH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (a : ℂ) (k : ℕ) :=
  ∑ j∈Finset.range (k+1),Complex.exp (-U.G.s*L x.2.2)^j * coeffH F e κ x a j

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T

theorem stable (out : Bool) (k : ℕ) : Series.Stable (Added.term F e κ x out) k (ceiling F k) := by
  refine ⟨fun j _ z hz => T.term_hol out j (by linarith),fun j hj z hz => ?_,fun _ hz => T.initial out hz⟩
  refine (T.term_le out j (by linarith)).trans ?_
  exact (Finset.single_le_sum (fun i _ => (reserve_pos F i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (le_add_of_nonneg_left zero_le_one)

omit T in
lemma eighth (F : Source U p f) (hz : ‖z‖ ≤ F.D.r/8) : ‖z/(F.D.r:ℂ)‖ ≤ 1/8 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos,div_le_iff₀ F.D.pos]
  linarith

theorem expansion (h : (H C S E β f R).Safe (x,a)) (ha : ‖a‖ ≤ R)
    (hr : R ≤ F.D.r/8) (k : ℕ) (hx : ‖factor U.G x.2.2‖ ≤ 1)
    (hs : k*ceiling F k*‖factor U.G x.2.2‖ ≤ 1/100) :
    ‖(H C S E β f R).finish (x,a)-trH F e κ x a k‖ ≤ F.D.r *
      (2*marginH F e κ x k + (1/2)*Series.size k (10*ceiling F k)*‖factor U.G x.2.2‖^(k+1)) := by
  let z := (H C S E β f R).finish (x,a)
  let y := z/(F.D.r:ℂ)
  let b := a/(F.D.r:ℂ)
  let r := factor U.G x.2.2
  let W := Series.eval (Series.solution (Added.term F e κ x true) (Added.term F e κ x false) b) k r
  have hv := (T.stable true k).recovery (T.stable false k) (eighth F (ha.trans hr)) (ceiling_one F k)
    hx hs (eighth F (h.bound.le.trans hr))
  have hn : ‖y-W‖ ≤ 2*marginH F e κ x k + (1/2)*Series.size k (10*ceiling F k)*‖r‖^(k+1) :=
    hv.trans (add_le_add_left (mul_le_mul_of_nonneg_left (T.endpoint h k) (by norm_num)) _)
  have hw : (F.D.r:ℂ)*W=trH F e κ x a k := by
    unfold W Series.eval trH coeffH b r factor
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_pow]; ring)
  have h₀ : (F.D.r:ℂ)*y=z := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  change ‖z-_‖ ≤ _
  rw [← h₀,← hw,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos]
  exact mul_le_mul_of_nonneg_left hn F.D.pos.le

end Regular
end Hilbert16.Interior.Contour.Added
