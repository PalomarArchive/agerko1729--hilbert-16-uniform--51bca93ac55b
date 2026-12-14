module

public import Hilbert16.Datum

@[expose] public section

/-! # Encoding the zero and nonzero pattern of a finite collection of tests -/

noncomputable section
open Set
namespace Hilbert16.Mask

variable {ι E Y : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def margin (a : E → ℝ) (f : ι → E → ℝ) (k : Finset ι) (z : E) := a z ^ 2 * ∏ i ∈ k, f i z ^ 2

def eqn (g : E → Y) (f : ι → E → ℝ) (k : Finset ι) (z : E) :=
  Domain.quad (g z,fun i : ι => if i ∈ k then 0 else f i z)

variable {a : E → ℝ} {f : ι → E → ℝ} {g : E → Y} {z : E} {k : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
theorem analytic_margin (ha : AnalyticAt ℝ a z) (hf : ∀ i, AnalyticAt ℝ (f i) z) :
    AnalyticAt ℝ (margin a f k) z :=
  (ha.fun_pow 2).mul (k.analyticAt_fun_prod fun i _ => (hf i).fun_pow 2)

theorem analytic_eqn (hg : AnalyticAt ℝ g z) (hf : ∀ i, AnalyticAt ℝ (f i) z) :
    AnalyticAt ℝ (eqn g f k) z := by
  have h (i : ι) : AnalyticAt ℝ (fun x => if i ∈ k then 0 else f i x) z := by
    split_ifs
    · exact analyticAt_const
    exact hf i
  exact (Domain.analytic_quad _).comp (hg.prod (analyticAt_pi_iff.mpr h))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] in
theorem positive : 0 < margin a f k z ↔ a z ≠ 0 ∧ ∀ i ∈ k, f i z ≠ 0 := by
  unfold margin
  constructor
  · intro h
    obtain ⟨ha,hf⟩ := mul_ne_zero_iff.mp h.ne'
    rw [Finset.prod_ne_zero_iff] at hf
    exact ⟨fun h => ha (by simp [h]),fun i hi h => hf i hi (by simp [h])⟩
  rintro ⟨ha,hf⟩
  exact mul_pos (sq_pos_of_ne_zero ha) (Finset.prod_pos fun i hi => sq_pos_of_ne_zero (hf i hi))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zero : eqn g f k z = 0 ↔ g z = 0 ∧ ∀ i ∉ k, f i z = 0 := by
  let h := fun i : ι => if i ∈ k then 0 else f i z
  change Domain.quad (g z,h) = 0 ↔ _
  rw [show Domain.quad (g z,h) = 0 ↔ (g z,h) = 0 by simp [Domain.quad]]
  constructor
  · intro he
    refine ⟨congrArg Prod.fst he,fun i hi => ?_⟩
    simpa [h,hi] using congrFun (congrArg Prod.snd he) i
  rintro ⟨hg,hf⟩
  refine Prod.ext hg ?_
  funext i
  by_cases hi : i ∈ k
  · simp [h,hi]
  simp [h,hi,hf i hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem choose (ha : a z ≠ 0) (hg : g z = 0) :
    ∃ k, 0 < margin a f k z ∧ eqn g f k z = 0 := by
  let k := Finset.univ.filter (fun i => f i z ≠ 0)
  have h (i) : i ∈ k ↔ f i z ≠ 0 := by simp [k]
  exact ⟨k,positive.mpr ⟨ha,fun i hi => (h i).mp hi⟩,zero.mpr ⟨hg,fun i hi => not_ne_iff.mp ((h i).not.mp hi)⟩⟩

end Hilbert16.Mask
