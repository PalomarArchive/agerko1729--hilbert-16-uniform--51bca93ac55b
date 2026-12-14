module

public import Hilbert16.Insertion.First.Perturb

@[expose] public section

/-! Augment a controlled horizontal Jacobian by the
unsolved time coordinate, using a bounded vertical derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} {r : Filter ι} {L : Floor r}

abbrev turnEquiv {B : Box} (A : B.Axis) :=
  (ContinuousLinearEquiv.prodAssoc ℝ B.X A.E ℝ).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr A.e)

theorem Controls.augment (J : (V × ℝ) ≃L[ℝ] H) (K : (W × ℝ) ≃L[ℝ] E)
    (old : H →L[ℝ] E) (lower : V →L[ℝ] W) (hs : ∀ v, old (J v) = K (lower v.1,v.2))
    (row : ι → H →L[ℝ] Z) (hor : ι → V →L[ℝ] Z)
    (hv : L.Moderate row) (hh : ∀ᶠ i in r, ∀ v, row i (J (v,0)) = hor i v)
    (ha : Controls L (fun i => lower.prod (hor i)) (fun _ => ContinuousLinearMap.id ℝ V)) :
    Controls L (fun i => old.prod (row i)) (fun _ => ContinuousLinearMap.id ℝ H) := by
  let a := (ContinuousLinearMap.fst ℝ V ℝ).comp J.symm.toContinuousLinearMap
  let t := (ContinuousLinearMap.snd ℝ V ℝ).comp J.symm.toContinuousLinearMap
  let d := J.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ V ℝ)
  let M := fun i => old.prod (row i)
  have he (v) : K.symm (old v) = (lower (a v), t v) := by
    have hu := hs (J.symm v)
    rw [J.apply_symm_apply] at hu
    rw [hu,K.symm_apply_apply]
    rfl
  have hj := (Controls.fst (L := L) (fun _ => old) row).linear K.symm.toContinuousLinearMap
  have hl : Controls L M (fun _ => lower.comp a) :=
    (hj.linear (ContinuousLinearMap.fst ℝ W ℝ)).congr .rfl
      (.of_forall fun _ => ContinuousLinearMap.ext fun v => congrArg Prod.fst (he v))
  have ht : Controls L M (fun _ => t) :=
    (hj.linear (ContinuousLinearMap.snd ℝ W ℝ)).congr .rfl
      (.of_forall fun _ => ContinuousLinearMap.ext fun v => congrArg Prod.snd (he v))
  have hu : Controls L M (fun i => (hor i).comp a) := by
    apply ((Controls.snd (fun _ => old) row).sub ((ht.linear d).post hv)).congr .rfl
    filter_upwards [hh] with i hi
    refine ContinuousLinearMap.ext fun v => ?_
    change row i v - row i (d (t v)) = hor i (a v)
    rw [← map_sub,← hi]
    congr 1
    change v - J (0,t v) = J (a v,0)
    rw [sub_eq_iff_eq_add,← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    exact (J.apply_symm_apply v).symm
  have hc : Controls L M (fun _ => a) := ha.recover (hl.pair hu)
  exact hc.reconstruct ht J.toContinuousLinearMap (.of_forall fun _ v => J.apply_symm_apply v)

end Hilbert16.Insertion
