module

public import Hilbert16.Flags.RateFaithful

@[expose] public section

/-! Coefficient preservation under transport along a real graph.
Finite additive shifts in the embedded scales are allowed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination
variable {α β : Type} {B J : Box} {D : System α} {V : System β} (G : StateGraph D B) (H : StateGraph V J)

lemma dependent_log {i : Fin (D.n+1)} (h : D.M.dep i) (w) :
    Real.log (G.W.Z i.rev w) = (∑ j, D.M.coeff i j * G.W.Z j.rev w) + D.bg i (G.state w) := by
  simp only [W,System.W,comp_apply,Fin.rev_rev,D.dependent h,Real.log_exp,push]

private lemma log_shift {l : Filter α} {f g : α → ℝ} (hf : Tendsto f l atTop)
    (hg : Tendsto g l atTop) {c : ℝ} (h : Tendsto (f-g) l (𝓝 c)) :
    Tendsto (fun w => Real.log (f w) - Real.log (g w)) l (𝓝 0) := by
  have ht := (h.mul (tendsto_inv_atTop_zero.comp hg)).add_const 1
  rw [mul_zero,zero_add] at ht
  have ha := ht.log one_ne_zero
  rw [Real.log_one] at ha
  refine ha.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0,hg.eventually_gt_atTop 0] with w hf hg
  change Real.log ((f w-g w) * (g w)⁻¹ + 1) = _
  rw [← Real.log_div hf.ne' hg.ne']
  congr 1
  field_simp
  ring

variable {G H} {g : J.X × J.Y → B.X × B.Y}

theorem faithful_of_shift (R : D.M.RateMap V.M) (ht : Tendsto g J.ranges B.ranges)
    (hs : ∀ i, ∃ c, Tendsto (G.W.Z i.rev ∘ g - H.W.Z (R.index i).rev) J.ranges (𝓝 c)) :
    R.Faithful := by
  intro i hi
  choose c hc using hs
  let j := R.index i
  have hv := log_shift ((G.W.grows _ _).comp ht) (H.W.grows _ _) (hc i)
  have hu := tendsto_finsetSum Finset.univ (fun k _ => (hc k).const_mul (D.M.coeff i k))
  have hx := ((D.bg_analytic i _).continuousAt.tendsto.comp G.target).comp ht
  have hy := (V.bg_analytic j _).continuousAt.tendsto.comp H.target
  apply sub_eq_zero.mp
  apply H.W.sum_limit_zero
  refine (((hu.add hx).sub hy).sub hv).congr' (.of_forall fun w => ?_)
  simp only [Pi.sub_apply,comp_apply,G.dependent_log hi,H.dependent_log (R.dep _ hi),sub_mul,mul_sub,
    Finset.sum_sub_distrib]
  rw [R.carry_dot]
  dsimp only [j]
  ring

theorem rateMap_faithful (P : G.chart.Cover H.chart g) : (rateMap P).Faithful :=
  faithful_of_shift (rateMap P) P.goes fun i => ⟨0,tendsto_const_nhds.congr'
    (((P.scale i).filter_mono J.ranges_le_nearby).mono fun _ h => (sub_eq_zero.mpr h).symm)⟩

end Hilbert16.Insertion.StateGraph

