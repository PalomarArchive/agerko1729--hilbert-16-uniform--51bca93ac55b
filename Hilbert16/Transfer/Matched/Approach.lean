module

public import Hilbert16.Transfer.Matched.Saves
public import Hilbert16.Transfer.Matched.Row
public import Hilbert16.Transfer.Root.Walk

@[expose] public section

/-! Slow polynomial costs and exponential decay on receding contours. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {v : α → Site} {s t d γ C : ℝ}
namespace Approach
variable (A : Approach l Y κ v γ)
include A

lemma grows : Tendsto κ l atTop := by
  refine tendsto_atTop_mono' _ ?_ A.size
  exact (A.fast 1 one_pos).mono fun _ h => (one_mul _).symm.le.trans h

lemma depth : Tendsto (fun i => (L (v i)).re) l atTop :=
  tendsto_atTop_mono' _ A.charge (A.size.const_mul_atTop A.pos)

lemma delay (hs : 0 ≤ s) : Saves l Y (s*γ) (fun i => Real.exp (-s*(L (v i)).re)) := by
  refine (Saves.exp A.size (s*γ)).mono (A.charge.mono (fun i hi => ⟨(Real.exp_pos _).le,?_⟩))
  rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left hi hs]

lemma optimal (hs : 0 < s) (d : ℝ) : Saves l Y d (fun i => Real.exp (-s*κ i)) := by
  refine (Saves.exp A.size d).mono ?_
  let u := max 1 d
  have ht : 0 < u := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [A.fast (u/s) (div_pos ht hs),A.size.eventually_ge_atTop 0] with i hi hv
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hs] at hi
  linarith [mul_le_mul_of_nonneg_right (show d≤u from le_max_right _ _) hv]

lemma cutoff (d : ℝ) : Saves l Y d (fun i => Real.exp (1-κ i)) := by
  simpa [sub_eq_add_neg,Real.exp_add] using (A.optimal one_pos d).scale (Real.exp 1)

lemma growth (ht : 0 ≤ t) : Saves l Y 0 (fun i => Real.exp (t*Real.log ‖Q (v i)‖)) := by
  rcases ht.eq_or_lt with (rfl|ht)
  · simpa using Saves.const A.size 1
  refine Saves.of_estimate A.size (fun _ => (Real.exp_pos _).le) (fun u hu => ?_)
  filter_upwards [A.slow (-u/t) (div_pos (neg_pos.mpr hu) ht)] with i hi
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at hi
  rw [Real.exp_le_exp,mul_comm t]; exact hi

lemma grow (a : ℝ) (ht : 0 ≤ t) : Saves l Y 0 (fun i => Real.exp (t*(a+Real.log ‖Q (v i)‖))) := by
  simpa only [mul_add,Real.exp_add] using (A.growth ht).scale (Real.exp (t*a))

lemma width : Saves l Y 0 (fun i => ‖Q (v i)‖) := by
  refine (A.growth zero_le_one).mono (.of_forall (fun i => ⟨norm_nonneg _,?_⟩))
  rw [one_mul]
  rcases (norm_nonneg (Q (v i))).eq_or_lt with (hh|hh)
  · rw [← hh]; exact (Real.exp_pos _).le
  exact (Real.exp_log hh).ge

lemma reach {e : α → Bool} (h : ∀ᶠ i in l, Admissible (e i) C (v i)) :
    Saves l Y 0 (fun i => ‖L (v i)‖) :=
  (A.width.scale 3).mono (h.mono (fun i hi => ⟨norm_nonneg _,by linarith [hi.reaches,norm_nonneg (q (v i))]⟩))

lemma aim (hs : 0 ≤ s) : Saves l Y (s*γ)
    (fun i => Real.exp (-min (κ i-1) (s*(L (v i)).re))) := by
  refine ((A.cutoff (s*γ)).add (A.delay hs)).mono (.of_forall (fun i => ⟨(Real.exp_pos _).le,?_⟩))
  rcases le_total (κ i-1) (s*(L (v i)).re) with (h|h)
  · rw [min_eq_left h,neg_sub]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [min_eq_right h,neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J : Set Z} {b : ℝ}
  (H : Transfer.Sector.Row J b s)

lemma order : ∀ᶠ i in l,8 ≤ H.pitch*κ i := (A.grows.const_mul_atTop H.pitch_pos).eventually_ge_atTop 8

lemma err (d : ℝ) : Saves l Y d (fun i => H.err (κ i)) :=
  (A.optimal (div_pos H.pitch_pos (by norm_num)) d).scale _

end Approach
end Hilbert16.Interior.Contour

