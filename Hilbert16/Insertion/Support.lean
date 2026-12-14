module

public import Hilbert16.Insertion.Response

@[expose] public section

/-!
# Support of a moderate linear combination of ordered scales

The fastest contributing node controls every other node
in the support. Cancellations with faster terms of zero
coefficient do not require bounds for those terms.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Elimination.Scales
open Flags
variable {B : Box} {n : ℕ} (W : Scales B n) {a : Exponent n} {j : Fin n}

variable {g : Filter (B.X × B.Y)} (hg : ∀ i, Tendsto (W.Z i) g atTop)
  (hs : ∀ i j, i < j → W.Z j =o[g] W.Z i)
include hg hs

theorem support_pos (ha : 0 < a) (hj : ofLex a j ≠ 0) :
    W.Z j =O[g] W.charge a := by
  obtain ⟨i,hi,hp⟩ := ha
  change 0 < ofLex a i at hp
  have ht (k : Fin n) (hk : k ≠ i) (hn : ofLex a k ≠ 0) : W.Z k =o[g] W.Z i := by
    rcases lt_or_gt_of_ne hk with he|he
    · exact (hn (hi k he).symm).elim
    exact hs i k he
  have hr : (W.charge a - ofLex a i • W.Z i) =o[g] W.Z i := by
    simpa only [charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) ht
  have hx := (controls_of_remainder hp (hg i) hr).2
  by_cases he : j = i
  · rwa [he]
  exact (ht j he hj).isBigO.trans hx

theorem support_bound (hj : ofLex a j ≠ 0) : W.Z j =O[g] W.charge a := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have ht := W.support_pos hg hs (neg_pos.mpr ha) (j := j) (neg_ne_zero.mpr hj)
    rw [W.charge_neg] at ht
    simpa only [Pi.neg_apply,neg_neg] using ht.neg_right
  · exact (hj rfl).elim
  exact W.support_pos hg hs ha hj

variable {ι : Type*} {l : Filter ι} {L : Floor l} {p : ι → B.X × B.Y}

omit hg hs in
theorem charge_bound (hm : L.Moderate (W.monomial a ∘ p)) (hv : L.Visible (W.monomial a ∘ p)) :
    L.Moderate (W.charge a ∘ p) := by
  refine (hm.add hv.inverse).of_le (Eventually.of_forall fun i => ?_)
  let t := W.charge a (p i)
  change ‖t‖ ≤ ‖Real.exp (-t) + (Real.exp (-t))⁻¹‖
  rw [← Real.exp_neg,neg_neg,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-t), Real.exp_pos t],
    by linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]⟩

end Hilbert16.Elimination.Scales
