module

public import Hilbert16.Insertion.FibreNewton

@[expose] public section

/-! Solve a perturbation with an arbitrarily small power loss
while preserving the calling point exactly. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.Workspace
open Elimination Box Reexpansion
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {c : W.slots.V × W.P} {ι : Type*} {l : Filter ι} {f : W.Inputs → E} {L : Floor l}
  {x : ι → W.Inputs} {j : ι → E →L[ℝ] W.Inputs} {g : ι → W.Inputs → E}

def tube (L : Floor l) (x : ι → W.Inputs) := fun i => W.fibre (x i) (L.r i)

structure Approaches (L : Floor l) (x : ι → W.Inputs) (f : W.Inputs → E) (g : ι → W.Inputs → E) : Prop where
  diff : ∀ᶠ q in over l (W.tube L x), DifferentiableAt ℝ (g q.1) q.2
  slope : (overFloor L (W.tube L x)).Negligible (fun q => fderiv ℝ (g q.1) q.2 - fderiv ℝ f q.2)
  residual : L.Negligible (fun i => g i (x i))

theorem correct (hf : Core (W.ranges c) f) (hx : Tendsto x l (W.ranges c)) (hj : L.Moderate j)
    (hj' : ∀ᶠ i in l, (∀ u, W.original (j i u) = 0) ∧ (fderiv ℝ f (x i)).comp (j i) = ContinuousLinearMap.id ℝ E)
    (hg : W.Approaches L x f g) :
    ∃ p : ι → W.Inputs, L.Negligible (fun i => p i - x i) ∧ ∀ᶠ i in l, W.original (p i) = W.original (x i) ∧ g i (p i) = 0 := by
  obtain ⟨k,hk⟩ := hj.coeff_one
  obtain ⟨M,hp,hb⟩ := hf.diff.slope.bound
  have ht := W.reaches hx L.zero
  have hm := over_iff.mp (ht.eventually (hf.diff.slope.diff.and hb))
  let G := fun i => g i ∘ W.vary (x i) (j i)
  let I := ContinuousLinearMap.id ℝ E
  have hu : Tendsto (fun i => (1+M)*L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul (1+M)
  have hn : ∀ᶠ i in l, Newton (G i) I 0 (L.r i ^ (k+(k+1))) := by
    filter_upwards [L.valid,hk,hj',hm,over_iff.mp (hg.diff.and (hg.slope (k+1))),
      hu.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))] with i hr hk hj hb he ht
    have hs : W.fibre (x i) (L.r i^(k+1)) ⊆ W.tube L x i := by
      refine inter_subset_inter_left _ (closedBall_subset_closedBall ?_)
      simpa only [pow_one] using pow_le_pow_of_le_one hr.1.le hr.2 (show 1 ≤ k+1 by omega)
    exact W.newton hr.1 hp ht hk hj.1 hj.2 (fun _ hy => hb _ (hs hy)) (fun _ hy => he _ (hs hy))
  have he : L.Negligible (cost (fun _ => I) G (fun _ => 0) (fun _ => 0)) := by
    refine cost_bound (Floor.moderate_const I) (hg.residual.neg.congr (Eventually.of_forall fun _ => ?_))
    simp only [G,comp_apply,vary,map_zero,add_zero,zero_sub]
  obtain ⟨y,hy,he⟩ := Reexpansion.solve hn he
  simp only [sub_zero] at hy
  have hh : L.Negligible (fun i => j i (y i)) := hy.product hj
    (Eventually.of_forall fun i => ((j i).le_opNorm _).trans_eq (mul_comm _ _))
  refine ⟨fun i => W.vary (x i) (j i) (y i),hh.congr (Eventually.of_forall fun _ => (add_sub_cancel_left _ _).symm),?_⟩
  filter_upwards [he,hj'] with i hi hj
  refine ⟨?_,hi.2.1⟩
  rw [vary,map_add,hj.1,add_zero]

end Hilbert16.Insertion.Workspace
