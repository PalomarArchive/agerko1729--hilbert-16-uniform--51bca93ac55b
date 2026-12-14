module

public import Hilbert16.Insertion.JetCore

@[expose] public section

/-! Approximate the value at a derivative centre by derivatives
evaluated at the displaced point, to arbitrary power accuracy at
each fixed mixed derivative order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Reexpansion Flags TrialSegment
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {l : Filter ι} {p : Filter P} {x : ι → P × ℝ}
  (L : Floor l) {f : P × ℝ → E}

def reverse (f : P × ℝ → E) : Reexpansion.Segment (P × ℝ) (P × ℝ) E :=
  ⟨id,fun z => -z.2,(0,1),f⟩

namespace reverse
variable (f)

theorem eq (z : P × ℝ) : (reverse f).goal z = f (z.1,0) := by
  rw [Segment.target]
  change f (z + -z.2 • (0,1)) = _
  congr 1
  ext <;> simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem goes (hx : Tendsto x l (p ×ˢ 𝓝 0)) :
    Tendsto ((reverse f).path ∘ sample x) (zone l) (p ×ˢ 𝓝 0) := by
  have hz : Tendsto (fun i : ι × ℝ => (x i.1).2) (zone l) (𝓝 0) :=
    (tendsto_snd.comp hx).comp tendsto_fst
  have hd : Tendsto (fun i : ι × ℝ => (x i.1).2 * (1-i.2)) (zone l) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hz.norm)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    rw [norm_mul,Real.norm_eq_abs (1-i.2),abs_of_nonneg (sub_nonneg.mpr hi.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hi.1)
  refine (((tendsto_fst.comp hx).comp tendsto_fst).prodMk hd).congr' (Eventually.of_forall fun i => ?_)
  apply Prod.ext
  · simp [Segment.path,reverse,sample]
  simp [Segment.path,reverse,sample]; ring

end reverse

variable [CompleteSpace P] [CompleteSpace E]

theorem Core.reverse_estimate (hf : Core (p ×ˢ 𝓝 0) f)
    (hx : Tendsto x l (p ×ˢ 𝓝 0)) {M : ℝ} (hh : ∀ᶠ i in l, |(x i).2| ≤ M * L.r i)
    (k n : ℕ) :
    JetRate l (clock L) x 0 k ((n:ℝ)-k) ((reverse f).goal - (reverse f).approximation n) := by
  let S := reverse f
  let X := P × ℝ
  let A := ContinuousLinearMap.snd ℝ ℝ X
  let W := -(ContinuousLinearMap.snd ℝ P ℝ).comp A
  let T := ContinuousLinearMap.fst ℝ ℝ X
  have hu : Tendsto (clock L ∘ Prod.fst) (zone l) atTop := (time L).comp tendsto_fst
  have hw : Implicit.Rate (zone l) (clock L ∘ Prod.fst) 1 (W ∘ sample x) := by
    have hb : Implicit.Rate (zone l) (clock L ∘ Prod.fst) 1 (L.r ∘ Prod.fst) := by
      intro d hd
      filter_upwards [tendsto_fst.eventually L.pos,tendsto_fst.eventually (weight L 1),
        hu.eventually_ge_atTop 0] with i hi he ht
      simp only [Nat.cast_one,pow_one] at he
      rw [comp_apply,Real.norm_of_nonneg hi.le,← he]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd.le) ht)
    have ht := (Implicit.Rate.const hu M).product hb (v := W ∘ sample x) (by
      filter_upwards [tendsto_fst.eventually hh,tendsto_fst.eventually L.pos] with i hi ht
      change ‖-(x i.1).2‖ ≤ ‖M‖ * ‖L.r i.1‖
      rw [norm_neg,Real.norm_of_nonneg ht.le]
      exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le))
    rwa [zero_add] at ht
  have hp (j) : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 j 0 W :=
    JetRate.clm hu W (hw.weaken zero_le_one)
  have ht : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 (k+1) 0 T := by
    apply JetRate.clm hu
    apply Implicit.Rate.bounded hu (B := 1)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    change |i.2| ≤ 1
    rw [abs_of_nonneg hi.1]; exact hi.2
  let e := fun z : ℝ × X => z.1 • (-z.2.2 • S.direction)
  have hE : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 (k+1) 0 e := by
    have he := (hp (k+1)).bilin (JetRate.const hu S.direction) hu (ContinuousLinearMap.lsmul ℝ ℝ)
    have hd := ht.bilin he hu (ContinuousLinearMap.lsmul ℝ ℝ)
    simp only [zero_add] at hd
    exact hd
  have ha := reverse.goes f hx
  have hg : Bounds l (clock L) x k 0 (S.derivative n ∘ S.path) :=
    rate_translate A hu hE (Core.tower (S := S) hf ha hu n)
  have hv : ∀ᶠ i in zone l, S.Valid (sample x i) :=
    (ha.eventually hf.analytic).mono fun _ hi => ⟨analyticAt_id,analyticAt_snd.neg,hi⟩
  have hr : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 1 k 1 (constantAlong S.pivot) :=
    charge (hp k) hw zero_le_one (by norm_num)
  simpa only [mul_one,add_zero] using Segment.estimate hv (time L) hr zero_le_one hg

end Hilbert16.Insertion
