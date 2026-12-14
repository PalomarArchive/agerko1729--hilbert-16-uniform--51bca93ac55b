module

public import Hilbert16.Insertion.ControlMaps

@[expose] public section

/-! The inverse Jacobian of width insertion costs a power of any seeing floor. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)
  {ι : Type*} {l : Filter ι} {p : ι → Space T.E.f} {L : Floor l}

theorem width_norm (q v) :
    ‖fderiv ℝ T.logWidth q v‖ = (T.width q)⁻¹ * ‖fderiv ℝ T.width q v‖ := by
  have ha := ((T.add.log_spec T.E.M.valid).1 q).differentiableAt
  have he : fderiv ℝ T.width q = T.width q • (-fderiv ℝ T.logWidth q) :=
    ha.hasFDerivAt.neg.exp.fderiv
  have hp : 0 < T.width q := Real.exp_pos _
  rw [he,smul_apply,neg_apply,norm_smul,norm_neg,Real.norm_of_nonneg hp.le,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem log_jet (ho : T.E.Ordered p l) (hb : L.Moderate (Prod.snd ∘ p)) (hv : L.Visible (T.width ∘ p))
    (hg : Tendsto (T.logWidth ∘ p) l atTop) (k : ℕ) : Paired L p p k T.logWidth := by
  have hm : L.Moderate (T.logWidth ∘ p) := by
    apply hv.inverse.of_le
    filter_upwards [hg.eventually_ge_atTop 0] with i hi
    change ‖T.logWidth (p i)‖ ≤ ‖(Real.exp (-T.logWidth (p i)))⁻¹‖
    rw [Real.exp_neg,inv_inv,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (show 0 ≤ T.logWidth (p i) from hi)]
    exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  have h : T.E.Comparison L p p := ⟨ho,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _),hb⟩
  exact h.form T.log_form hm

def jacobian (q : Space T.E.f) := T.old.prod (fderiv ℝ T.width q)

theorem controls (ho : T.E.Ordered p l) (hb : L.Moderate (Prod.snd ∘ p)) (hv : L.Visible (T.width ∘ p))
    (hg : Tendsto (T.logWidth ∘ p) l atTop) :
    Controls L (T.jacobian ∘ p) (fun _ => ContinuousLinearMap.id ℝ (Space T.E.f)) := by
  obtain ⟨C,K,hC,hK,ht⟩ := T.full_bound
  have hm : L.Moderate (fun i => ‖fderiv ℝ T.logWidth (p i)‖) :=
    (T.log_jet ho hb hv hg 1).2.2.2.value.bound.norm
  let a := fun i => C*(T.width (p i))⁻¹
  let b := fun i => (C*‖fderiv ℝ T.logWidth (p i)‖ + 1)*K
  have ha : L.Moderate a := (Floor.moderate_const C).mul hv.inverse
  have hh : L.Moderate b := (((Floor.moderate_const C).mul hm).add (Floor.moderate_const 1)).mul (Floor.moderate_const K)
  refine ⟨_,ha.add hh,?_⟩
  filter_upwards [T.high_of_ordered ho] with i hi
  have ha : 0 ≤ a i := mul_nonneg hC (inv_nonneg.mpr (Real.exp_pos _).le)
  have hb : 0 ≤ b i := by unfold b; positivity
  refine ⟨add_nonneg ha hb,fun v => ?_⟩
  have h := ht (p i) hi v
  rw [T.width_norm,← mul_assoc] at h
  apply h.trans
  change a i * ‖fderiv ℝ T.width (p i) v‖ + b i * ‖T.old v‖ ≤
    (a i + b i) * ‖(T.old v,fderiv ℝ T.width (p i) v)‖
  rw [add_mul,Prod.norm_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

end Hilbert16.Insertion.Extension
