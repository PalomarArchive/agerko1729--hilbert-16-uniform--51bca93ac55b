module

public import Hilbert16.Transfer.Gevrey.JetBounds
public import Hilbert16.Implicit.Loss

@[expose] public section

/-! Composition estimates for jets of varying smooth fields.
The inner change may have subexponential losses. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

structure Orders (l : Filter ι) (U : ι → ℝ) (a : ℝ) (n : ℕ) (x : ι → X) (f : ι → X → Y) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ n (f i) (x i)
  bound : ∀ k ≤ n, Rate l U a (fun i => iteratedFDeriv ℝ k (f i) (x i))

theorem Orders.congr {h : ι → X → Y} (hf : Orders l U a n x f)
    (he : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] h i) : Orders l U a n x h :=
  ⟨(hf.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,fun k hk =>
    (hf.bound k hk).congr (he.mono fun _ h => (h.iteratedFDeriv ℝ k).eq_of_nhds)⟩

theorem Orders.uniform (h : Orders l U a n x f) {b : ℝ} (hb : b < a) :
    ∀ᶠ i in l, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f i) (x i)‖ ≤ Real.exp (-b*U i) := by
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr
    (fun k hk => h.bound k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ hb)] with i hi k hk
  exact hi _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

include hu in
theorem Orders.comp (hg : Orders l U a n (fun i => f i (x i)) g) (hf : Orders l U 0 n x f) :
    Orders l U a n x (fun i => g i ∘ f i) := by
  refine ⟨(hg.smooth.and hf.smooth).mono fun i h => h.1.comp (x i) h.2,fun k hk b hb => ?_⟩
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  let d := (c-b) / (k+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hc) (by positivity)
  have he : d * (k+1) = c-b := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hu.eventually_ge_atTop 0,hg.smooth,hf.smooth,hg.uniform hc',hf.uniform (neg_lt_zero.mpr hd),
    (Rate.const hu (k.factorial:ℝ)) _ (neg_lt_zero.mpr hd)] with i hi hg hf ht hv hw
  simp only [neg_neg] at hv hw
  have hv' (j : ℕ) (hp : 1 ≤ j) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ Real.exp (d*U i)^j :=
    (hv j (hj.trans hk)).trans (by simpa only [pow_one] using pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (mul_nonneg hd.le hi)) hp)
  calc
    _ ≤ (k.factorial:ℝ)*Real.exp (-c*U i)*Real.exp (d*U i)^k :=
      Transfer.Gevrey.jet_comp hf hg hk hv' (fun j hj => ht j (hj.trans hk))
    _ ≤ Real.exp (d*U i)*Real.exp (-c*U i)*Real.exp (d*U i)^k := by
      gcongr; exact (le_abs_self _).trans hw
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1; linear_combination U i * he


end Hilbert16.Flags.Response
