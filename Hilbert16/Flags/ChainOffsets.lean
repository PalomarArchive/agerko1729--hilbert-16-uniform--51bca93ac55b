module

public import Hilbert16.Flags.ChainLoss

@[expose] public section

/-! Propagation of a small signed offset through a finite logarithmic recursion. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
section
variable {α : Type} {D : System α} {B : Box}
  {H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  (h : H.Linked bg)
include h

theorem Linked.branch_offsets {F : B.X × B.Y → Space D.f}
    (he : Prod.fst ∘ F =ᶠ[B.nearby] Prod.fst ∘ H.push)
    (hb : ∀ i,D.M.dep i → H.Weighted bg (D.branch i) (D.bg i ∘ Prod.snd ∘ F - D.bg i ∘ H.state))
    (i : Fin (D.n+1)) : H.Weighted bg (D.Chain i) (D.node i ∘ F - H.W.Z i.rev) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hu (j) : H.Weighted bg (D.branch i) (D.M.coeff i j • (D.node j ∘ F - H.W.Z j.rev)) := by
        by_cases hj : D.M.coeff i j = 0
        · rw [hj,zero_smul]; exact Weighted.zero
        refine ((ih _ ((D.M.coeff_le_child hj).trans_lt (D.M.child_lt hi))).smul _).mono ?_
        rintro _ (rfl|⟨t,ht,rfl⟩)
        · exact .nil _
        exact .cons hi hj ht
      have hv := (Weighted.sum Finset.univ fun j _ => hu j).add (hb i hi)
      refine ((hv.exp h (.inl rfl)).scale h hi).congr (.of_forall fun w => ?_)
      simp only [W,System.W,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,comp_apply,Fin.rev_rev,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,D.dependent hi,push,
        mul_one,← Real.exp_add]
      congr 2
      ring
    refine Weighted.zero.congr (he.mono fun w hw => ?_)
    simp only [W,System.W,Pi.sub_apply,comp_apply,Fin.rev_rev,D.free_node hi,Pi.zero_apply]
    exact (sub_eq_zero.mpr (congrFun hw _)).symm

end

variable {α : Type} {D : System α} {B E : Box} {G : StateGraph D B}
  {A : B.Axis} {H : StateGraph D A.rest} {a : A.rest.Scalar}

def AxisCosts (G : StateGraph D B) (A : B.Axis) (c : Fin (D.n+1) → ℝ) :=
  ∀ i,D.M.dep i → ∃ s : A.E → ℝ,
    ∀ᶠ w in B.nearby,D.bg i (G.state w) = s (A.coords w.2).1 + c i * (A.coords w.2).2

lemma AffineAxis.costs (h : G.AffineAxis A) : ∃ c,G.AxisCosts A c := by
  have hc i : ∃ c : ℝ,D.M.dep i → ∃ s : A.E → ℝ,
      ∀ᶠ w in B.nearby,D.bg i (G.state w) = s (A.coords w.2).1 + c * (A.coords w.2).2 := by
    by_cases hi : D.M.dep i
    · obtain ⟨s,c,_,hs⟩ := h _ hi
      exact ⟨c,fun _ => ⟨s,hs⟩⟩
    exact ⟨0,fun hj => (hi hj).elim⟩
  choose c hc using hc
  exact ⟨c,hc⟩

variable {I : StateGraph D E} {bg : Fin (D.n+1) → ComplexSpace E.Y → ℂ}
  {p : E.X × E.Y → A.rest.X × A.rest.Y} {t : E.Scalar}

theorem AxisCosts.displacements {c} (h : G.AxisCosts A c) (r : G.Frozen H a) (hi : I.Linked bg)
    (hp : Tendsto p E.nearby A.rest.nearby) (he : I.push =ᶠ[E.nearby] H.push ∘ p)
    (ht : I.Weighted bg (D.changes c) (t-a ∘ p)) (i : Fin (D.n+1)) :
    I.Weighted bg (D.Chain i) (G.W.Z i.rev ∘ (fun w => A.put (p w,t w)) - I.W.Z i.rev) := by
  let u := fun w => A.put (p w,t w)
  have hu : Tendsto t E.nearby (𝓝 A.t) := by
    have hs := (ht.limit (.inl rfl)).add (r.limit.comp hp)
    simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hs
  have hg := A.put_nearby.comp (hp.prodMk hu)
  have he' := (he.trans (r.state.comp_tendsto hp)).symm
  have hf : Prod.fst ∘ (G.push ∘ u) =ᶠ[E.nearby] Prod.fst ∘ I.push := he'.fun_comp Prod.fst
  have hb (j) (hj : D.M.dep j) : I.Weighted bg (D.branch j) (D.bg j ∘ Prod.snd ∘ (G.push ∘ u) - D.bg j ∘ I.state) := by
    obtain ⟨s,ha⟩ := h _ hj
    have hv : I.Weighted bg (D.branch j) (c j • (t-a ∘ p)) := by
      by_cases hc : c j = 0
      · rw [hc,zero_smul];exact Weighted.zero
      exact (ht.smul _).mono fun _ h => .inr ⟨j,hj,hc,h⟩
    refine hv.congr ?_
    filter_upwards [hg.eventually ha,((plan_ambient r.limit).comp hp).eventually ha,he'] with w hu hv he
    have hs := congrArg (D.bg j ∘ Prod.snd) he
    change D.bg j (G.state (A.put (p w,a (p w)))) = D.bg j (I.state w) at hs
    change c j * (t w - a (p w)) = D.bg j (G.state (A.put (p w,t w))) - D.bg j (I.state w)
    simp only [comp_apply,Box.Axis.plan,coords_put] at hu hv
    rw [← hs,hu,hv]
    ring
  simpa only [W,System.W,Fin.rev_rev,comp_assoc] using hi.branch_offsets hf hb i

end Hilbert16.Insertion.StateGraph
