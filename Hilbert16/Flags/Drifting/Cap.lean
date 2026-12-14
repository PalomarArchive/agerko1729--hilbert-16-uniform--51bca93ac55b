module

public import Hilbert16.Flags.Drifting.Norm

@[expose] public section

/-! Polynomial losses for jets of smooth expressions with
an exponentially small common defect. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.CauchyGreen
variable {T δ : ℝ} {z : ℂ} {k l : ℕ} {f g : ℂ → ℂ}

structure JetCap (T δ : ℝ) (z : ℂ) (k : ℕ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiffAt ℝ 2 f z
  regular : jetNorm f z ≤ T^k
  error : jetNorm (dbar f) z ≤ T^k * δ

namespace JetCap
variable (hT : 2 ≤ T) (hd : 0 ≤ δ)
include hT hd

lemma mono (hf : JetCap T δ z k f) (hk : k ≤ l) : JetCap T δ z l f := by
  have he := pow_le_pow_right₀ (show 1 ≤ T by linarith) hk
  exact ⟨hf.smooth,hf.regular.trans he,hf.error.trans (mul_le_mul_of_nonneg_right he hd)⟩

lemma analytic (hf : AnalyticAt ℂ f z) (hr : jetNorm f z ≤ T^k) : JetCap T δ z k f :=
  ⟨hf.restrictScalars.contDiffAt,hr,by rw [dbar_jet_zero hf]; positivity⟩

lemma zero : JetCap T δ z 0 (fun _ => 0) := analytic hT hd analyticAt_const (by simp [jetNorm])

omit hd in
lemma cost_add : T^k + T^l ≤ T^(max k l+1) := by
  rw [pow_succ]
  have hu : 1 ≤ T := by linarith
  linarith [pow_le_pow_right₀ hu (le_max_left k l),pow_le_pow_right₀ hu (le_max_right k l),
    mul_le_mul_of_nonneg_left hT (pow_nonneg (zero_le_one.trans hu) (max k l))]

lemma add (hf : JetCap T δ z k f) (hg : JetCap T δ z l g) :
    JetCap T δ z (max k l+1) (fun w => f w+g w) := by
  refine ⟨hf.smooth.add hg.smooth,?_,?_⟩
  · exact (jetNorm_add (hf.smooth.differentiableAt (by norm_num)) (hg.smooth.differentiableAt (by norm_num))).trans
      ((add_le_add hf.regular hg.regular).trans (cost_add hT))
  refine (dbar_jet_add hf.smooth hg.smooth).trans ((add_le_add hf.error hg.error).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (cost_add hT) hd

omit hd in
lemma compose (hf : JetCap T δ z k f) (hg : AnalyticAt ℂ g (f z))
    (h₀ : ‖g (f z)‖ ≤ T^l) (h₁ : ‖deriv g (f z)‖ ≤ T^l)
    (h₂ : ‖deriv (deriv g) (f z)‖ ≤ T^l) :
    JetCap T δ z (l+k+1+k) (g ∘ f) := by
  have ht : 1 ≤ T := by linarith
  have hu (G : ℂ → ℂ) (hG : AnalyticAt ℂ G (f z)) (h₀ : ‖G (f z)‖ ≤ T^l)
      (h₁ : ‖deriv G (f z)‖ ≤ T^l) : jetNorm (G ∘ f) z ≤ T^(l+k+1) := by
    rw [jetNorm_comp (hf.smooth.differentiableAt (by norm_num)) hG.differentiableAt]
    have he := mul_le_mul h₁ ((deriv_le_jetNorm _ _).trans hf.regular) (norm_nonneg _) (by positivity)
    rw [← pow_add] at he
    refine (add_le_add h₀ he).trans ?_
    simpa only [max_eq_right (Nat.le_add_right l k)] using cost_add (k := l) (l := l+k) hT
  refine ⟨hg.restrictScalars.contDiffAt.comp z hf.smooth,
    (hu _ hg h₀ h₁).trans (pow_le_pow_right₀ ht (Nat.le_add_right _ _)),?_⟩
  rw [pow_add,mul_assoc]
  exact (dbar_jet_comp hf.smooth hg).trans
    (mul_le_mul (hu _ hg.deriv h₁ h₂) hf.error (jetNorm_nonneg _ _) (by positivity))

omit hd in
lemma scale (hf : JetCap T δ z k f) (c : ℂ) (hc : ‖c‖ ≤ T) :
    JetCap T δ z (1+k+k+1+k) (fun w => c * f w) := by
  let g := fun w : ℂ => c*w
  have he : deriv g = fun _ => c := funext fun w => by simp [g]
  have hg : AnalyticAt ℂ g (f z) := analyticAt_const.mul analyticAt_id
  have hr : ‖g (f z)‖ ≤ T^(1+k) := by
    rw [pow_add,pow_one,show g (f z)=c*f z from rfl,norm_mul]
    exact mul_le_mul hc ((val_le_jetNorm _ _).trans hf.regular) (norm_nonneg _) (by linarith)
  have h₁ : ‖deriv g (f z)‖ ≤ T^(1+k) := by
    rw [he]
    exact hc.trans (le_self_pow₀ (by linarith) (by omega))
  have h₂ : ‖deriv (deriv g) (f z)‖ ≤ T^(1+k) := by rw [he,deriv_const,norm_zero]; positivity
  exact hf.compose hT hg hr h₁ h₂

omit hd in
lemma exp (hf : JetCap T δ z k f) (he : ‖Complex.exp (f z)‖ ≤ T^2) :
    JetCap T δ z (2+k+1+k) (Complex.exp ∘ f) := by
  have hh : deriv Complex.exp = Complex.exp := funext fun z => (Complex.hasDerivAt_exp z).deriv
  exact hf.compose hT analyticAt_cexp he (by rwa [hh]) (by rwa [hh,hh])

end JetCap
end Hilbert16.CauchyGreen
