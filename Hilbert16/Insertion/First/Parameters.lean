module

public import Hilbert16.Insertion.First.Derivative

@[expose] public section

/-! In a narrow lift the extra ordinary parameters are
recovered from the nonexact rows divided by a visible power. -/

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
    {ι : Type*} {r : Filter ι} {L : Floor r} {x : ι → V}
    {a : V → E} {b : E → H} {c : V → Z} {J : ι → V →L[ℝ] Z}

theorem Core.power {u : V → ℝ} (hu : Core l u) (k : ℕ) : Core l (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Core.const 1
  | succ k ih => rw [pow_succ]; exact ih.smul hu

theorem Controls.weighted {u : V → ℝ} {v : V → E}
    (hu : ∀ᶠ i in r, DifferentiableAt ℝ u (x i)) (hv : ∀ᶠ i in r, DifferentiableAt ℝ v (x i))
    (hw : L.Visible (u ∘ x)) (hb : L.Moderate (v ∘ x))
    (hf : Controls L J (fderiv ℝ (u • v) ∘ x)) (hd : Controls L J (fderiv ℝ u ∘ x)) :
    Controls L J (fderiv ℝ v ∘ x) := by
  let B := fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight (v (x i))
  have hB : L.Moderate B := (Floor.moderate_const (ContinuousLinearMap.id ℝ ℝ)).product hb
    (.of_forall fun _ => (ContinuousLinearMap.norm_smulRight_apply _ _).le)
  refine ((hf.sub (hd.post hB)).scalar hw.inverse).congr .rfl ?_
  filter_upwards [hu,hv,hw.nonzero] with i hi hj hk
  change (u (x i))⁻¹ • (fderiv ℝ (u • v) (x i) - (fderiv ℝ u (x i)).smulRight (v (x i))) = _
  rw [(hi.hasFDerivAt.smul hj.hasFDerivAt).fderiv,add_sub_cancel_right,inv_smul_smul₀ (show u (x i) ≠ 0 from hk)]
  rfl

namespace AddParams
variable {K : GraphRules} {X : Vertex K} {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {y : ℕ → P} (T : AddParams X.graph X.good y)

abbrev all := (T.free.prodCongr T.split).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
abbrev control := (ContinuousLinearMap.snd ℝ X.points P).comp T.all.toContinuousLinearMap

theorem all_eq (z) : T.all z = (T.old z,T.control z) :=
  Prod.ext (T.exact_old z).symm rfl

variable {p : V → T.box.X × T.box.Y}

theorem recover (hp : ∀ᶠ i in r, DifferentiableAt ℝ p (x i))
    (ho : Controls L J (fderiv ℝ (T.old ∘ p) ∘ x)) (hc : Controls L J (fderiv ℝ (T.control ∘ p) ∘ x)) :
    Controls L J (fderiv ℝ p ∘ x) := by
  refine ((ho.pair hc).linear T.all.symm.toContinuousLinearMap).congr .rfl ?_
  filter_upwards [hp] with i hi
  simp only [comp_apply,(T.old.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv,
    (T.control.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.ext fun z => ?_
  change T.all.symm (T.old _,T.control _) = _
  rw [← T.all_eq,T.all.symm_apply_apply]
  rfl

theorem rescaled [FiniteDimensional ℝ P] {v : X.points → P} {u : X.box.Scalar} (k : ℕ)
    (hl : Tendsto (p ∘ x) r T.box.ranges) (hp : ∀ᶠ i in r, DifferentiableAt ℝ p (x i))
    (hu : Core X.box.ranges u) (hv : Core X.box.ranges v) (hw : L.Visible (u ∘ T.old ∘ p ∘ x))
    (he : ∀ᶠ i in r, v ∘ T.old ∘ p =ᶠ[𝓝 (x i)] fun z => u (T.old (p z)) ^ k • T.control (p z))
    (hc : Controls L J (fderiv ℝ (T.old ∘ p) ∘ x)) :
    Controls L J (fderiv ℝ p ∘ x) := by
  have ht := T.goes.comp hl
  have hd := hp.mono fun _ h => T.old.differentiableAt.comp _ h
  have hb : L.Moderate (T.control ∘ p ∘ x) :=
    Floor.moderate_of_limit (v := (T.split T.box.b).2) ((continuous_snd.tendsto (T.split T.box.b)).comp
      ((T.split.continuous.tendsto _).comp (tendsto_snd.comp hl)))
  have hh := (hu.power k).slope
  have h₁ := hc.forward hd (ht.eventually hv.slope.diff) (hv.slope.moderate ht)
  have h₂ := hc.forward hd (ht.eventually hh.diff) (hh.moderate ht)
  apply T.recover hp hc
  apply Controls.weighted (u := (u^k) ∘ T.old ∘ p) _ (hp.mono fun _ h => T.control.differentiableAt.comp _ h)
    (hw.pow k) hb (h₁.germ he) h₂
  filter_upwards [hd,ht.eventually hh.diff] with i hi hj
  change DifferentiableAt ℝ (u^k) ((T.old ∘ p) (x i)) at hj
  exact hj.comp _ hi

end AddParams
end Hilbert16.Insertion
