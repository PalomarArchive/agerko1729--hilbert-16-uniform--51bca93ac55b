module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Exponential decay on a filter

The parameter of the filter can include a test index as well as
a point on that test. The rate and the prefactor are fixed before
the point varies.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}

/-- A real additive constant in the exponent permits any positive prefactor. -/
def Estimate (l : Filter X) (V : X → ℝ) (F : X → ℂ) (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ x in l, ‖F x‖ ≤ Real.exp (B - c * V x)

def Decays (l : Filter X) (V : X → ℝ) (F : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Estimate l V F c

def Subexponential (l : Filter X) (V : X → ℝ) (F : X → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → Estimate l V F (-c)

theorem Estimate.weaken {a b : ℝ} (h : Estimate l V F a)
    (hV : ∀ᶠ x in l, 0 ≤ V x) (hab : b ≤ a) : Estimate l V F b := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [h,hV] with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hab hv) _))

theorem Estimate.mul {a b : ℝ} (h : Estimate l V F a) (k : Estimate l V G b) :
    Estimate l V (F*G) (a+b) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨A+B,?_⟩
  filter_upwards [h,k] with x hx kx
  rw [Pi.mul_apply,norm_mul,show A+B-(a+b)*V x = (A-a*V x)+(B-b*V x) by ring,Real.exp_add]
  exact mul_le_mul hx kx (norm_nonneg _) (Real.exp_pos _).le

theorem Estimate.add {c : ℝ} (h : Estimate l V F c) (k : Estimate l V G c) :
    Estimate l V (F+G) c := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨Real.log (Real.exp A + Real.exp B),?_⟩
  filter_upwards [h,k] with x hx kx
  refine ((norm_add_le _ _).trans (add_le_add hx kx)).trans_eq ?_
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (by positivity),add_div]

theorem Decays.add (h : Decays l V F) (k : Decays l V G)
    (hV : ∀ᶠ x in l, 0 ≤ V x) : Decays l V (F+G) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨min a b,lt_min ha hb,
    (h.weaken hV (min_le_left _ _)).add (k.weaken hV (min_le_right _ _))⟩

theorem Decays.sum {ι : Type*} {s : Finset ι} {g : ι → X → ℂ}
    (h : ∀ i ∈ s, Decays l V (g i)) (hV : ∀ᶠ x in l, 0 ≤ V x) :
    Decays l V (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨1,one_pos,0,Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) hV

/-- Losses of logarithmic size o(V) leave a positive rate. -/
theorem Decays.mul_subexponential (h : Decays l V F) (k : Subexponential l V G) :
    Decays l V (F*G) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a + -(a/2), by linarith, h.mul (k (a/2) (half_pos ha))⟩

theorem Estimate.absorb {c d : ℝ} (h : Estimate l V F c)
    (hV : Tendsto V l atTop) (hd : d < c) : ∀ᶠ x in l, ‖F x‖ ≤ Real.exp (-d*V x) := by
  obtain ⟨B,h⟩ := h
  filter_upwards [h,(hV.const_mul_atTop (sub_pos.mpr hd)).eventually (eventually_ge_atTop B)]
    with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))

def weight (Z : X → ℂ) (b : ℝ) (x : X) : ℂ := Complex.exp (b * Z x)

@[simp] theorem norm_weight (Z : X → ℂ) (b : ℝ) (x : X) :
    ‖weight Z b x‖ = Real.exp (b * (Z x).re) := by
  simp [weight,Complex.norm_exp,Complex.mul_re]

theorem weight_mul (Z : X → ℂ) (a b : ℝ) : weight Z a * weight Z b = weight Z (a+b) := by
  ext x
  simp [weight,add_mul,Complex.exp_add]

theorem weight_bound {Z : X → ℂ} {b c : ℝ} (h : ∀ᶠ x in l, b * (Z x).re ≤ -c * V x) :
    Estimate l V (weight Z b) c :=
  ⟨0,h.mono fun x hx => by simpa only [norm_weight, zero_sub, neg_mul, Real.exp_le_exp] using hx⟩

end Hilbert16.Expansion
