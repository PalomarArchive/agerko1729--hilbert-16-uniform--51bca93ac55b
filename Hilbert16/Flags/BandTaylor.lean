module

public import Hilbert16.Flags.BandComposition
public import Hilbert16.Flags.TaylorWords

@[expose] public section

/-!
# Uniform Taylor estimates in exponentially small band increments

The centers may range throughout a compact part of the
analytic domain. Each local word expansion supplies an
absolutely summable majorant for the unretained words.
-/

noncomputable section
open Filter Function Set Metric Topology
namespace Hilbert16.Flags.Generated
open TrialSegment
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [DecidableEq I]
  {F : Space E I ℂ → ℂ} {b y : E} (T : WordExpansion b F)

omit [Fintype I] [DecidableEq I] in
theorem prod_word_le {z : I → ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (w : List I) :
    ‖(w.map z).prod‖ ≤ r^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ']
    exact mul_le_mul (hz i) ih (norm_nonneg _) hr

theorem WordExpansion.tail {z : I → ℂ} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hy : y ∈ ball b T.radius) (hz : ∀ i, ‖z i‖ ≤ T.span * r) (N : ℕ) :
    ‖F (y,z) - ∑ w ∈ short I N, T.coeff w y * (w.map z).prod‖ ≤ (∑' w, T.bound w) * r^N := by
  have hs := T.span_pos.le
  have ht : ‖z‖ ≤ T.span := (pi_norm_le_iff_of_nonneg hs).mpr fun i =>
    (hz i).trans (mul_le_of_le_one_right hs hr.2)
  have hh := (T.sums y hy z ht).sub (partial_sum (short I N) (fun w => T.coeff w y * (w.map z).prod))
  refine hh.norm_le_of_bounded (T.summable.hasSum.mul_right _) fun w => ?_
  have hb := T.majorant y hy w
  have hp : 0 ≤ T.bound w := (mul_nonneg (norm_nonneg _) (pow_nonneg hs _)).trans hb
  by_cases hw : w ∈ short I N
  · simpa only [ite_eq_left hw,sub_self,norm_zero] using mul_nonneg hp (pow_nonneg hr.1 N)
  have hn : N ≤ w.length := not_lt.mp (mt mem_short.mpr hw)
  rw [ite_eq_right hw,sub_zero,norm_mul]
  refine (mul_le_mul_of_nonneg_left (prod_word_le (mul_nonneg hs hr.1) hz w) (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul hb (pow_le_pow_of_le_one hr.1 hr.2 hn) (pow_nonneg hr.1 _) hp

def translated (F : (I → ℂ) → ℂ) (q : Space (I → ℂ) I ℂ) := F (q.1+q.2)
def divided (F : (I → ℂ) → ℂ) := jetWord (translated F)

omit [DecidableEq I] in
theorem analytic_translated {F : (I → ℂ) → ℂ} {y : I → ℂ} (h : AnalyticAt ℂ F y) :
    AnalyticAt ℂ (translated F) (y,0) :=
  h.comp_of_eq (analyticAt_fst.add analyticAt_snd) (by simp)

theorem analytic_divided {F : (I → ℂ) → ℂ} {J : Set (I → ℂ)} (h : AnalyticOnNhd ℂ F J)
    (w : List I) : AnalyticOnNhd ℂ (divided F w) J :=
  fun _ hx => analytic_jetTuple _ _ (analytic_translated (h _ hx))

variable {X : Type*} {l : Filter X} {V : X → ℝ}

theorem absorb_constant (hg : Tendsto V l atTop) {a d C r : ℝ} (hd : d < a) (hr : 0 < r) :
    ∀ᶠ x in l, C * Real.exp (-a * V x) ≤ r * Real.exp (-d * V x) := by
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hg.const_mul_atTop (sub_pos.mpr hd)))
  have ht : Tendsto (fun x => C * Real.exp (-((a-d)*V x))) l (𝓝 0) := by
    simpa only [comp_apply,mul_zero] using hh.const_mul C
  filter_upwards [ht.eventually (eventually_le_nhds hr)] with x hx
  have he : -a * V x = -((a-d)*V x) + -d * V x := by ring
  rw [he,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le

def taylor (F : (I → ℂ) → ℂ) (b z : I → ℂ) (N : ℕ) :=
  ∑ w ∈ short I N, divided F w b * (w.map z).prod

theorem taylor_estimate (hg : Tendsto V l atTop) {K : Set (I → ℂ)} (hK : IsCompact K)
    {F : (I → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ F K) {b z : X → I → ℂ}
    (hb : ∀ᶠ x in l, b x ∈ K) {a d : ℝ} (ha : 0 < a)
    (hz : ∀ i, Hilbert16.Expansion.Estimate l V (fun x => z x i) a) {N : ℕ} (hd : d < N * (a/2)) :
    Hilbert16.Expansion.Estimate l V (fun x => F (b x + z x) - taylor F (b x) (z x) N) d := by
  refine ⟨0,eventually_compact hK hb fun m hm y hy ht => ?_⟩
  obtain ⟨T,hT⟩ := exists_jetWords (analytic_translated (hf _ hy))
  have harg : ∀ᶠ x in l, ∀ i, ‖z x i‖ ≤ T.span * Real.exp (-(a/2)*V x) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨C,hC⟩ := hz i
    filter_upwards [hC,absorb_constant (C := Real.exp C) hg (half_lt_self ha) T.span_pos] with x hx he
    rw [sub_eq_add_neg,← neg_mul,Real.exp_add] at hx
    exact hx.trans he
  have hbound := absorb_constant (C := ∑' w, T.bound w) hg hd zero_lt_one
  filter_upwards [ht.eventually (ball_mem_nhds y T.radius_pos),harg.filter_mono hm,hbound.filter_mono hm,
    (hg.eventually_ge_atTop 0).filter_mono hm] with x hx hz hu hv
  have hr : Real.exp (-(a/2)*V x) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv)⟩
  have he := T.tail hr hx hz N
  rw [hT,← Real.exp_nat_mul,show (N:ℝ) * (-(a/2)*V x) = -(N*(a/2))*V x from by ring] at he
  simpa only [translated,taylor,divided,one_mul,zero_sub,neg_mul] using he.trans hu

end Hilbert16.Flags.Generated
