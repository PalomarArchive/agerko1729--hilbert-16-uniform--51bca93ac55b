module

public import Hilbert16.Flags.DampedScales

@[expose] public section

/-! Derivative feedback through a bounded analytic reading is absorbed
by the vanishing derivative of its positive monomials. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {α I E : Type} {B : Box} {D : System α} (G : StateGraph D B)

lemma args_eq {s : I → Exponent (D.n+1)} :
    G.W.args s = fun p => (p.2,D.powers s (G.push p)) := by
  funext p
  exact Prod.ext rfl (funext fun i => congrFun (G.mono (s i)) p)

lemma push_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in B.ranges, ‖fderiv ℝ G.push z‖ ≤ C + ‖fderiv ℝ G.state z‖ := by
  let A := G.free.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ B.X B.Y)
  refine ⟨‖A‖,norm_nonneg _,?_⟩
  filter_upwards [G.analytic] with z hz
  have hh := A.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt
  change HasFDerivAt G.push _ z at hh
  rw [hh.fderiv,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : B.X × B.Y → E}

theorem read_slope (hf : G.W.AnalyticRead F) :
    (∀ᶠ z in B.ranges, DifferentiableAt ℝ F z) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in B.ranges, ‖fderiv ℝ F z‖ ≤ C + ‖fderiv ℝ G.state z‖/2 := by
  obtain ⟨I,hI,s,f,hs,hh,he⟩ := hf
  have ht : Tendsto (G.W.args s) B.ranges (𝓝 (B.b,0)) :=
    tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun i => G.W.small (hs i) _)
  let C := ‖fderiv ℝ f (B.b,0)‖+1
  have hC : 0 < C := by unfold C; positivity
  have hb := (hh.fderiv.continuousAt.tendsto.comp ht).norm.eventually_le_const (lt_add_one _)
  have hm := ((D.powers_derivative hs G.c).comp G.goes).norm
  rw [norm_zero] at hm
  have hq := hm.eventually_le_const (by positivity : (0:ℝ)<1/(2*C))
  obtain ⟨A,hA,hu⟩ := G.push_bound
  let T := ContinuousLinearMap.snd ℝ B.X B.Y
  let J := C * ‖T‖ + A/2
  have hJ : 0 ≤ J := by unfold J; positivity
  suffices ∀ᶠ z in B.ranges, DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ J + ‖fderiv ℝ G.state z‖/2 from
    ⟨this.mono (fun _ h => h.1),J,hJ,this.mono (fun _ h => h.2)⟩
  filter_upwards [G.smooth,ht.eventually hh.eventually_analyticAt,hb,hq,hu,eventually_bind.mp he] with z hz hf hb hq hu he
  let U := fderiv ℝ (D.powers s) (G.push z)
  let V := fderiv ℝ G.push z
  have hx : HasFDerivAt (G.W.args s) (T.prod (U.comp V)) z := by
    rw [G.args_eq]
    exact hasFDerivAt_snd.prodMk ((D.powers_analytic _ _).differentiableAt.hasFDerivAt.comp z hz.differentiableAt.hasFDerivAt)
  have hd := (hf.differentiableAt.hasFDerivAt.comp z hx).congr_of_eventuallyEq (Filter.EventuallyEq.symm he)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  apply le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  calc
    _ ≤ C * (‖T‖ + ‖U.comp V‖) := mul_le_mul hb (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) ((norm_nonneg _).trans (le_max_left _ _)) hC.le
    _ ≤ C * (‖T‖ + 1/(2*C) * (A + ‖fderiv ℝ G.state z‖)) := by
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hq hu (norm_nonneg _) (by positivity))
    _ = _ := by unfold J; field_simp; ring

variable {G}
theorem Regular.tame (h : G.Regular) : G.Tame := by
  obtain ⟨hd,C,hC,hb⟩ := G.read_slope h.2
  exact ⟨hd,2*C,by positivity,hb.mono fun _ hx => by linarith⟩

theorem Tame.read {F : B.X × B.Y → E} (h : G.Tame) (hf : G.W.AnalyticRead F) : BoundedSlope B.ranges F := by
  obtain ⟨hd,C,hC,hb⟩ := G.read_slope hf
  obtain ⟨A,hA,ha⟩ := h.bound
  exact ⟨hd,C+A/2,by positivity,(hb.and ha).mono fun _ hx => by linarith [hx.1,hx.2]⟩

end Hilbert16.Insertion.StateGraph

