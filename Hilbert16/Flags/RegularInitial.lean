module

public import Hilbert16.Flags.RegularRules

@[expose] public section

/-! Every initial saturated chart satisfies the convergent graph calculus. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.System
open Flags Elimination Scales
variable {α : Type} (D : System α) {i : Fin (D.n+1)}

def logForm (i : Fin (D.n+1)) : D.box.Scalar :=
  (∑ j, D.M.coeff i j • D.node j) + fun w => D.bg i w.2

lemma exp_form (h : D.M.dep i) : D.node i = Real.exp ∘ D.logForm i := by
  funext p; simpa [logForm,Finset.sum_apply] using D.dependent h p

lemma log_form_mem (i) : D.logForm i ∈ D.W.forms := by
  apply D.W.forms.add_mem (D.W.forms.sum_mem (fun j _ => D.W.forms.smul_mem _ ?_))
  · exact ⟨0,(D.affine_bg i).choose,(D.affine_bg i).choose_spec.choose,by simp [bg]⟩
  simpa only [W,Fin.rev_rev] using D.W.scale_mem j.rev

lemma regular_node (hi : D.M.dep i) : D.W.Regular (D.node i) := by
  rw [D.exp_form hi]
  exact D.W.regular_exp (D.log_form_mem i)

theorem node_derivatives (i : Fin (D.n+1)) : D.W.Derivatives (D.node i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hh (j) : D.W.Derivatives (D.M.coeff i j • D.node j) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Derivatives.affine D.W 0 0
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have ha : D.W.Derivatives (D.logForm i) := (Derivatives.sum _ fun j _ => hh j).add
        (Derivatives.affine D.W ((D.affine_bg i).choose.comp (ContinuousLinearMap.snd ℝ _ _))
          (D.affine_bg i).choose_spec.choose)
      rw [D.exp_form hi]
      exact ha.exp (D.W.regular_exp (D.log_form_mem i))
    rw [D.free_node hi]
    exact (Derivatives.affine D.W (freeCoord D.f (D.index hi)) 0).congr (.of_forall fun _ => add_zero _)

theorem differential : D.W.Differential := fun i => D.node_derivatives i.rev

theorem regular_initial (ht : D.Total) : (StateGraph.initial D ht).Regular :=
  ⟨D.differential,D.W.read_ordinary analyticAt_id⟩

end Hilbert16.Insertion.System

