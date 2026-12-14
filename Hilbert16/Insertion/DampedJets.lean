module

public import Hilbert16.Insertion.NodeJets

@[expose] public section

/-! Exponential damping of mixed derivatives on independent chart inputs. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Reexpansion
variable {ι : Type*} {l : Filter ι} {L : Floor l}
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Vanishes (L : Floor l) (p : ι → V) (k : ℕ) (f : V → E) :=
  Reexpansion.Jets L p p k (fun _ => f) (fun _ _ => 0)

namespace Vanishes
variable {p : ι → V} {k : ℕ}

theorem small {f : V → E} (h : Vanishes L p k f) : L.Negligible (f ∘ p) :=
  h.value.error.congr (Eventually.of_forall fun _ => sub_zero _)

theorem derivative {f : V → E} (h : Vanishes L p (k+1) f) : Vanishes L p k (fderiv ℝ f) := by
  refine h.2.2.2.congr (Eventually.of_forall fun _ => .rfl) (Eventually.of_forall fun _ => ?_)
  exact Eventually.of_forall fun _ => fderiv_const_apply _

theorem exp {f : V → ℝ} (h : Paired L p p k f) (hm : L.Negligible (Real.exp ∘ f ∘ p)) :
    Vanishes L p k (Real.exp ∘ f) := by
  have hv : Compared L (Real.exp ∘ f ∘ p) (fun _ => 0) :=
    ⟨hm.moderate,hm.congr (Eventually.of_forall fun i => (sub_zero _).symm)⟩
  induction k with
  | zero => exact hv
  | succ k ih =>
    have ht := (ih h.lower).bilin h.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
    refine Jets.construct hv (h.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.exp) ?_ ht
    refine Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_
    change HasFDerivAt (fun _ : V => (0:ℝ)) ((0:ℝ) • fderiv ℝ f z) z
    rw [zero_smul]
    exact hasFDerivAt_const _ _

end Vanishes

variable {u : ι → ℝ} (hu : Tendsto u l atTop)

def inverseScale : Floor l := ⟨(fun i => (u i)⁻¹),
  (hu.eventually_gt_atTop 0).mono (fun _ h => inv_pos.mpr h),tendsto_inv_atTop_zero.comp hu⟩

theorem inverseScale_bound : (inverseScale hu).Moderate u := by
  refine ⟨1,1,one_pos,?_⟩
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  change ‖u i‖ * (u i)⁻¹ ^ 1 ≤ 1
  rw [Real.norm_of_nonneg hi.le,pow_one,mul_inv_cancel₀ hi.ne']

theorem inverseScale_small : (inverseScale hu).Negligible (fun i => Real.exp (-u i)) := by
  intro n
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu
  filter_upwards [ht.eventually (eventually_le_nhds zero_lt_one),hu.eventually_gt_atTop 0] with i he hi
  change ‖Real.exp (-u i)‖ ≤ (u i)⁻¹ ^ n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,inv_pow,← one_div,le_div_iff₀ (pow_pos hi n),mul_comm]
  exact he

theorem System.damped {α : Type} (D : System α) {v : Space D.f → ℝ}
    {p : ι → Space D.f} {b : Y D.f} (ho : D.Ordered p l) (hy : Tendsto (Prod.snd ∘ p) l (𝓝 b))
    (hv : v ∈ D.W.forms) (ht : Tendsto (v ∘ p) l atTop) (k : ℕ) :
    Vanishes (inverseScale ht) p k (Real.exp ∘ (-v)) := by
  have T : D.Comparison (inverseScale ht) p p :=
    ⟨ho,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _),Floor.moderate_of_limit hy⟩
  exact Vanishes.exp (T.form hv (inverseScale_bound ht)).neg (inverseScale_small ht)

end Hilbert16.Insertion
