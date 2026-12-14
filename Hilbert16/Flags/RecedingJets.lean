module

public import Hilbert16.Flags.SeedJets
public import Hilbert16.Flags.ArcTravel

@[expose] public section

/-! Closure of receding jets under analytic ordinary operations. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : Filter β} {z : β → ℂ}
    {y u : E} {f g : β → ℂ → E} {N : ℕ}

structure RecedingJets (m : Filter β) (y : E) (N : ℕ) (f : β → ℂ → E) (z : β → ℂ) : Prop where
  smooth : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)
  value : Tendsto (fun x => f x (z x)) m (𝓝 y)
  jets : ∀ k,0 < k → k ≤ N → Tendsto (fun x => ‖iteratedFDeriv ℝ k (f x) (z x)‖) m (𝓝 0)

lemma RecedingJets.add (h : RecedingJets m y N f z) (t : RecedingJets m u N g z) :
    RecedingJets m (y+u) N (f+g) z := by
  refine ⟨(h.smooth.and t.smooth).mono fun _ a => a.1.add a.2,h.value.add t.value,fun k hk hh => ?_⟩
  have hv := (h.jets k hk hh).add (t.jets k hk hh)
  rw [add_zero] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [h.smooth,t.smooth] with x hx ht
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hx.of_le (by exact_mod_cast hh)) (ht.of_le (by exact_mod_cast hh))]
  exact norm_add_le _ _

lemma RecedingJets.mono (h : RecedingJets m y N f z) {q : Filter β} (hq : q ≤ m) :
    RecedingJets q y N f z :=
  ⟨h.smooth.filter_mono hq,h.value.mono_left hq,fun k hk hN => (h.jets k hk hN).mono_left hq⟩

lemma RecedingJets.comp (h : RecedingJets m y N f z) {G : E → F} (hG : ContDiffAt ℝ N G y) :
    RecedingJets m (G y) N (fun x => G ∘ f x) z := by
  have ha := h.value.eventually (hG.eventually (by simp))
  refine ⟨(h.smooth.and ha).mono fun _ hh => hh.2.comp _ hh.1,
    hG.continuousAt.tendsto.comp h.value,fun k hk hh => ?_⟩
  let B := (∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j G y‖) + 1
  have hb : ∀ᶠ x in m,∀ j ≤ k,‖iteratedFDeriv ℝ j G (f x (z x))‖ ≤ B := by
    simp_rw [← Finset.mem_Iic]
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj' := (Finset.mem_Iic.mp hj).trans hh
    have he := (hG.continuousAt_iteratedFDeriv (by exact_mod_cast hj')).norm.tendsto.comp h.value
    exact he.eventually_le_const (lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j G y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))) (lt_add_one _))
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ => he.trans_le (norm_nonneg _),fun ε he => ?_⟩
  have he' : ∀ᶠ t in 𝓝[>] (0:ℝ),(k.factorial:ℝ)*B*t^k < ε := by
    have ht : Continuous (fun t : ℝ => (k.factorial:ℝ)*B*t^k) := by fun_prop
    exact ((ht.continuousAt.tendsto (x:=0)).eventually_lt_const (by simpa only [zero_pow hk.ne',mul_zero] using he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,he⟩ := ((Layout.TestPath.small_parameters one_pos).and he').exists
  have ht' : ∀ᶠ x in m,∀ j ∈ Finset.Icc 1 k,‖iteratedFDeriv ℝ j (f x) (z x)‖ ≤ t^j :=
    (eventually_all_finset _).mpr fun j hj => (h.jets j (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hh)).eventually_le_const
      (pow_pos ht.1 _)
  filter_upwards [h.smooth,ha,hb,ht'] with x hx ha hb hc
  exact (Transfer.Gevrey.jet_comp hx ha hh (fun j hj hk => hc j (Finset.mem_Icc.mpr ⟨hj,hk⟩)) hb).trans_lt he

end Hilbert16.Flags


