module

public import Hilbert16.Expansion.Decay
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-!
# Absorbing subexponential losses (§6.30)

An arbitrary index filter can express uniform estimates on a
polydisc. At rate zero this is the logarithmic loss condition.
Every strictly smaller exponent is available after a finite
number of operations.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Implicit

variable {ι : Type*} {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

def Rate (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f : ι → E) : Prop :=
  ∀ d : ℝ, d < a → ∀ᶠ i in l, ‖f i‖ ≤ Real.exp (-d*U i)

variable {l : Filter ι} {U : ι → ℝ} {a b : ℝ} {f g : ι → E}

namespace Rate

theorem of_estimate {f : ι → ℂ} (hf : Expansion.Estimate l U f a) (hU : Tendsto U l atTop) :
    Rate l U a f := fun _ hd => hf.absorb hU hd

theorem of_subexponential {f : ι → ℂ} (hf : Expansion.Subexponential l U f)
    (hU : Tendsto U l atTop) : Rate l U 0 f :=
  fun d hd => (hf (-d/2) (by linarith)).absorb hU (by linarith)

theorem decays {f : ι → ℂ} (hf : Rate l U a f) (ha : 0 < a) :
    Expansion.Decays l U f := by
  refine ⟨a/2,half_pos ha,0,?_⟩
  simpa only [zero_sub,neg_mul] using hf _ (half_lt_self ha)

theorem weaken (h : Rate l U a f) (hb : b ≤ a) : Rate l U b f :=
  fun _ hd => h _ (hd.trans_le hb)

theorem of_le {g : ι → F} (h : Rate l U a f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    Rate l U a g := fun _ hd => (he.and (h _ hd)).mono fun _ hi => hi.1.trans hi.2

theorem congr (h : Rate l U a f) (he : f =ᶠ[l] g) : Rate l U a g :=
  h.of_le (he.mono fun _ hi => by rw [hi])

theorem neg (h : Rate l U a f) : Rate l U a (fun i => - f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)

theorem zero (he : ∀ᶠ i in l, f i = 0) : Rate l U a f :=
  fun _ _ => he.mono fun _ hi => by rw [hi,norm_zero]; positivity

theorem bounded (hU : Tendsto U l atTop) {B : ℝ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ B) :
    Rate l U 0 f := by
  intro d hd
  have he := Real.tendsto_exp_atTop.comp (hU.const_mul_atTop (neg_pos.mpr hd))
  exact (hf.and (he.eventually (eventually_ge_atTop B))).mono fun _ h => h.1.trans h.2

theorem const (hU : Tendsto U l atTop) (x : E) : Rate l U 0 (fun _ => x) :=
  bounded hU (B := ‖x‖) (Eventually.of_forall fun _ => le_rfl)

theorem add (h : Rate l U a f) (k : Rate l U a g) (hU : Tendsto U l atTop) :
    Rate l U a (fun i => f i + g i) := by
  intro d hd
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  have he := Real.tendsto_exp_atTop.comp (hU.const_mul_atTop (sub_pos.mpr hc))
  filter_upwards [h c hc',k c hc',he.eventually (eventually_ge_atTop 2)] with i hi hj hu
  calc
    _ ≤ 2 * Real.exp (-c*U i) := by linarith [norm_add_le (f i) (g i)]
    _ ≤ Real.exp ((c-d)*U i) * Real.exp (-c*U i) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem product {g : ι → F} {v : ι → G} (h : Rate l U a f) (k : Rate l U b g)
    (he : ∀ᶠ i in l, ‖v i‖ ≤ ‖f i‖ * ‖g i‖) : Rate l U (a+b) v := by
  intro d hd
  let c := (a-b+d)/2
  filter_upwards [he,h c (by unfold c; linarith),k (d-c) (by unfold c; linarith)] with i hi hf hg
  apply (hi.trans (mul_le_mul hf hg (norm_nonneg _) (by positivity))).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : ι → E →L[ℝ] F}
    (h : Rate l U a A) (k : Rate l U b f) : Rate l U (a+b) (fun i => A i (f i)) :=
  h.product k (Eventually.of_forall fun i => (A i).le_opNorm _)

theorem linear [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Rate l U a f)
    (hU : Tendsto U l atTop) (A : E →L[ℝ] F) : Rate l U a (fun i => A (f i)) := by
  simpa only [zero_add] using (const hU A).apply h

end Rate
end Hilbert16.Implicit
