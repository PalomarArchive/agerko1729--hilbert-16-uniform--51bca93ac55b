module

public import Hilbert16.Flags.TrialTaylor

@[expose] public section

/-! The contact of two analytic arcs and the induced
difference under a strictly differentiable map. -/

noncomputable section
open Set Function Filter Topology Asymptotics
namespace Hilbert16.Flags.DiscEstimate
variable {a : ℂ} {f : ℂ → ℂ} {k : ℕ}

lemma rest_analytic (ha : AnalyticAt ℂ f a) (k : ℕ) : AnalyticAt ℂ (rest f a k) a :=
  ⟨_,ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope k⟩

theorem contact_quotient (ha : AnalyticAt ℂ f a)
    (hh : ∀ j < k,iteratedDeriv j f a = 0) :
    Tendsto (fun z => f z/(z-a)^k) (𝓝[≠] a) (𝓝 (iteratedDeriv k f a/(k.factorial:ℂ))) := by
  rw [← rest_coeff ha]
  refine ((rest_analytic ha k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  have hp : poly f a k z = 0 := Finset.sum_eq_zero fun j hj => by simp [hh _ (Finset.mem_range.mp hj)]
  have he := remainder ha k z
  rw [hp,sub_zero] at he
  rw [eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hz)),mul_comm]
  exact he.symm

theorem quotient_contact (ha : AnalyticAt ℂ f a) {c : ℂ} (ht : Tendsto (fun z => f z/(z-a)^k) (𝓝[≠] a) (𝓝 c)) :
    (∀ j < k,iteratedDeriv j f a = 0) ∧ iteratedDeriv k f a/(k.factorial:ℂ) = c := by
  have he : ∀ j < k,iteratedDeriv j f a = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hu := contact_quotient ha (fun i hi => ih i hi (hi.trans hj))
      have hv : Tendsto (fun z : ℂ => (z-a)^(k-j)) (𝓝[≠] a) (𝓝 0) := by
        have ht := ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).pow (k-j)
        rw [sub_self,zero_pow (by omega)] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have hq : Tendsto (fun z => f z/(z-a)^j) (𝓝[≠] a) (𝓝 0) := by
        have hh := ht.mul hv
        rw [mul_zero] at hh
        refine hh.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with z hz
        have he := sub_ne_zero.mpr (show z ≠ a from hz)
        have hw : (z-a)^k = (z-a)^j*(z-a)^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hj.le]
        rw [hw,div_mul_eq_div_div,div_mul_cancel₀ _ (pow_ne_zero _ he)]
      exact (div_eq_zero_iff.mp (tendsto_nhds_unique hu hq)).resolve_right (by exact_mod_cast Nat.factorial_ne_zero j)
  exact ⟨he,tendsto_nhds_unique (contact_quotient ha he) ht⟩

theorem strict_division {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : Filter β}
    {H : E → ℂ} {x y : β → E} {s : β → ℂ} {w v : E} (hH : HasStrictFDerivAt H (fderiv ℂ H w) w)
    (hx : Tendsto x m (𝓝 w)) (hy : Tendsto y m (𝓝 w))
    (ht : Tendsto (fun z => s z • (x z - y z)) m (𝓝 v)) :
    Tendsto (fun z => s z * (H (x z)-H (y z))) m (𝓝 (fderiv ℂ H w v)) := by
  let A := fderiv ℂ H w
  have he := hH.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have hs : (fun z => s z*(H (x z)-H (y z)-A (x z-y z))) =o[m] (fun z => s z • (x z-y z)) := by
    refine isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [he.bound hc] with z hz
    rw [norm_mul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hv := (isLittleO_one_iff ℝ).mp (hs.trans_isBigO (ht.isBigO_one ℝ))
  have hu := hv.add ((A.continuous.tendsto v).comp ht)
  rw [zero_add] at hu
  refine hu.congr' (.of_forall fun z => ?_)
  simp only [comp_apply,map_smul,smul_eq_mul,mul_sub,sub_add_cancel]

end Hilbert16.Flags.DiscEstimate

