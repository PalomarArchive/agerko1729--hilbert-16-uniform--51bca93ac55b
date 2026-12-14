module

public import Hilbert16.Flags.Grouped

@[expose] public section

/-!
# A leading coefficient or exact vanishing for convergent flag combinations

Limits hold at every ordinary point in one ball and along any
filter on which all positive monomials tend to zero. In the
complex case the phases can be unbounded. The zero case gives
an exact identity on the common argument domain.
-/

noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated.Expansion
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}
  (T : Expansion b F) (A : Generators n P I)
  (χ : Multiplicative (Exponent n) →* (α → K))

def remainder (a e : Exponent n) (y : E) (t : α) : K :=
  if e = a then 0 else χ (.ofAdd (e-a)) t * T.coeff A e y

theorem remainder_eq (a : Exponent n) {y : E} {t : α} (hy : y ∈ ball b T.radius)
    (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    ∑' e, T.remainder A χ a e y t = χ (.ofAdd (-a)) t * A.read χ F y t - T.coeff A a y := by
  have hh := ((T.grouped A χ hy ht).mul_left (χ (.ofAdd (-a)) t)).sub
    (hasSum_ite_eq a (T.coeff A a y))
  refine (hh.congr_fun fun e => ?_).tsum_eq
  have he : χ (.ofAdd (-a)) t * χ (.ofAdd e) t = χ (.ofAdd (e-a)) t := by
    rw [sub_eq_add_neg,add_comm]
    exact (congrFun (map_mul χ (.ofAdd (-a)) (.ofAdd e)) t).symm
  simp only [remainder,← mul_assoc,he]
  by_cases h : e = a <;> simp [h]

variable [NormedSpace ℝ E]

theorem vanishes (h : T.array A = 0) {y : E} {t : α}
    (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) : A.read χ F y t = 0 := by
  have hz (e) : T.coeff A e y = 0 := T.zero_on A (by rw [h]; rfl) hy
  have hh := T.grouped A χ hy ht
  simp only [hz,mul_zero] at hh
  exact hh.unique hasSum_zero

variable {l : Filter α} {a : Exponent n} {ord : α → E} {y : E}

theorem remainder_small (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y))
    (hz : ∀ e, e < a → (T.array A).coeff e = 0) :
    Tendsto (fun t => ∑' e, T.remainder A χ a e (ord t) t) l (𝓝 0) := by
  let B := fun e => ∑ u ∈ A.terms e, T.bound u
  have hB : Summable B := (A.group T.summable.hasSum).summable
  have hnon (e) : 0 ≤ B e := Finset.sum_nonneg fun _ _ => T.nonneg _
  have hout := ho.eventually (isOpen_ball.mem_nhds hy)
  have he (e) : Tendsto (fun t => T.remainder A χ a e (ord t) t) l (𝓝 0) := by
    rcases lt_trichotomy e a with hlt | rfl | hgt
    · apply tendsto_const_nhds.congr'
      filter_upwards [hout] with t ht
      simp [remainder,T.zero_on A (hz e hlt) ht]
    · simpa [remainder] using (tendsto_const_nhds (x := (0:K)) (f := l))
    · have hh := (hχ _ (sub_pos.mpr hgt)).mul ((T.analytic A e _ hy).continuousAt.tendsto.comp ho)
      simpa [remainder,hgt.ne',Function.comp_def] using hh
  have hb : ∀ᶠ t in l, ∀ e, ‖T.remainder A χ a e (ord t) t‖ ≤ B e := by
    filter_upwards [hout,A.uniform_tail χ hχ a T.pos] with t ht hu e
    rcases lt_trichotomy e a with hlt | rfl | hgt
    · simpa [remainder,T.zero_on A (hz e hlt) ht] using hnon e
    · simpa [remainder] using hnon e
    · rw [remainder,ite_eq_right hgt.ne',coeff,Finset.sum_apply,Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u him => ?_)
      have hi := A.mem_terms.mp him
      rw [norm_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hi ▸ hu u (hi.symm ▸ hgt)) (norm_nonneg _)).trans
        (T.majorant ht u)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hB he hb

/-- The order can be any lower bound of the formal support.
At the least exponent the limiting germ is nonzero. -/
theorem scaled_limit (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y))
    (hz : ∀ e, e < a → (T.array A).coeff e = 0) :
    Tendsto (fun t => χ (.ofAdd (-a)) t * A.read χ F (ord t) t) l (𝓝 (T.coeff A a y)) := by
  have hm := (T.remainder_small A χ hχ hy ho hz).add
    ((T.analytic A a _ hy).continuousAt.tendsto.comp ho)
  rw [zero_add] at hm
  apply hm.congr'
  filter_upwards [ho.eventually (isOpen_ball.mem_nhds hy),
    (tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
      (eventually_le_nhds T.pos)] with t ht hv
  simp only [Function.comp_apply,T.remainder_eq A χ a ht hv,sub_add_cancel]

theorem zero_eventually (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y)) (hz : T.array A = 0) :
    ∀ᶠ t in l, A.read χ F (ord t) t = 0 := by
  filter_upwards [ho.eventually (isOpen_ball.mem_nhds hy),
    (tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
      (eventually_le_nhds T.pos)] with t ht hv
  exact T.vanishes A χ hz ht hv

end Hilbert16.Flags.Generated.Expansion
