module

public import Hilbert16.Flags.PhysicalSolve

@[expose] public section

/-! Independent ordinary backgrounds give convergent derivatives of the dependent scales. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} (W : Scales B n)

lemma Derivatives.ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) : W.Derivatives (g ∘ Prod.snd) := by
  have hs : Tendsto Prod.snd B.nearby (𝓝 B.b) :=
    Box.tendsto_nearby tendsto_snd (Eventually.of_forall fun _ => continuousAt_snd)
  have hh := hs.eventually hg.eventually_analyticAt
  refine ⟨hh.mono fun _ h => h.comp analyticAt_snd,fun v => (W.regular_ordinary (analytic_diff hg v.2)).congr ?_⟩
  filter_upwards [hh] with w hw
  exact congrArg (fun d : B.X × B.Y →L[ℝ] ℝ => d v)
    (hw.differentiableAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv.symm

end Hilbert16.Elimination.Scales

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Elimination.Scales
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)

def IndependentBG := ∀ i, D.M.dep i → ∃ g : B.Y → ℝ, AnalyticAt ℝ g B.b ∧
  D.bg i ∘ G.state =ᶠ[B.nearby] g ∘ Prod.snd

variable {G}
lemma Probe.independent {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ}
    (p : G.Probe ξ bg Prod.snd) (h : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (ξ B.b)) :
    G.IndependentBG := by
  intro i hi
  refine ⟨Complex.re ∘ bg i ∘ ξ,(Complex.reCLM.analyticAt _).comp
    (((h i hi).restrictScalars (𝕜 := ℝ)).comp p.analytic),?_⟩
  exact p.linked.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm

private lemma dependent_eq {i} (hi : D.M.dep i) (w : B.X × B.Y) :
    G.W.Z i.rev w = Real.exp ((∑ j, D.M.coeff i j • G.W.Z j.rev) w + D.bg i (G.state w)) := by
  simpa only [W,System.W,push,comp_apply,Fin.rev_rev,Pi.smul_apply,smul_eq_mul,Finset.sum_apply] using D.dependent hi (G.push w)

theorem differential_of_state
    (hb : ∀ i, D.M.dep i → G.W.AnalyticRead (D.bg i ∘ G.state))
    (ha : ∀ i, D.M.dep i → G.W.Derivatives (D.bg i ∘ G.state)) : G.W.Differential := by
  suffices ∀ i : Fin (D.n+1), G.W.Derivatives (G.W.Z i.rev) by
    intro i; simpa only [Fin.rev_rev] using this i.rev
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · let v := ∑ j, D.M.coeff i j • G.W.Z j.rev
      have hr : v ∈ G.W.forms :=
        G.W.forms.sum_mem (fun j _ => G.W.forms.smul_mem _ (G.W.scale_mem j.rev))
      have hh (j) : G.W.Derivatives (D.M.coeff i j • G.W.Z j.rev) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          exact Derivatives.ordinary G.W (g := fun _ => 0) analyticAt_const
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have ht := (Derivatives.sum Finset.univ fun j _ => hh j).add (ha _ hi)
      have hd : G.W.Regular (Real.exp ∘ (v + D.bg i ∘ G.state)) :=
        (Scales.corrected_exp (G.W.corrected.add_mem (Scales.forms_le_corrected hr) (hb _ hi).corrected)).choose_spec.2
      exact (ht.exp hd).congr (.of_forall fun w => (dependent_eq hi w).symm)
    let L := (ContinuousLinearMap.proj (D.index hi)).comp (G.free.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ B.X B.Y))
    refine (Derivatives.affine G.W L 0).congr (.of_forall fun w => ?_)
    simp only [W,System.W,Fin.rev_rev,comp_apply,D.free_node hi,add_zero]
    rfl

theorem IndependentBG.differential (h : G.IndependentBG) : G.W.Differential := by
  refine differential_of_state ?_ ?_
  · intro i hi
    obtain ⟨g,hg,he⟩ := h i hi
    exact (G.W.read_ordinary hg).congr he.symm
  intro i hi
  obtain ⟨g,hg,he⟩ := h i hi
  exact (Derivatives.ordinary G.W hg).congr he.symm

end Hilbert16.Insertion.StateGraph



