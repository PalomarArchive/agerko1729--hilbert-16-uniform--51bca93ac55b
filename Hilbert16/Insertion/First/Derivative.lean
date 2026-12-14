module

public import Hilbert16.Insertion.First.Perturb

@[expose] public section

/-! Derivative recovery under composition and under a
constraint whose value vanishes on the new chart. -/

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

namespace Controls

theorem germ {u : V → E} (h : Controls L J (fderiv ℝ a ∘ x))
    (hu : ∀ᶠ i in r, a =ᶠ[𝓝 (x i)] u) : Controls L J (fderiv ℝ u ∘ x) :=
  h.congr .rfl (hu.mono fun _ hi => hi.fderiv_eq)

theorem forward (h : Controls L J (fderiv ℝ a ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hc : L.Moderate (fderiv ℝ b ∘ a ∘ x)) : Controls L J (fderiv ℝ (b ∘ a) ∘ x) :=
  (h.post hc).congr .rfl ((ha.and hb).mono fun i hi => (hi.2.hasFDerivAt.comp (x i) hi.1.hasFDerivAt).fderiv.symm)

theorem backward (h : Controls L J (fderiv ℝ (b ∘ a) ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hc : Controls L (fderiv ℝ b ∘ a ∘ x) (fun _ => ContinuousLinearMap.id ℝ E)) :
    Controls L J (fderiv ℝ a ∘ x) :=
  hc.recover (h.congr .rfl ((ha.and hb).mono fun i hi => (hi.2.hasFDerivAt.comp (x i) hi.1.hasFDerivAt).fderiv))

theorem section_zero (p : E →L[ℝ] Z) (q : H →L[ℝ] W)
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (hb : ∀ᶠ i in r, DifferentiableAt ℝ b (a (x i)))
    (hz : ∀ᶠ i in r, q ∘ b ∘ a =ᶠ[𝓝 (x i)] 0)
    (hc : Controls L (fun i => p.prod (q.comp (fderiv ℝ b (a (x i))))) (fun _ => ContinuousLinearMap.id ℝ E)) :
    Controls L (fderiv ℝ (p ∘ a) ∘ x) (fderiv ℝ a ∘ x) := by
  apply hc.recover
  apply ((Controls.refl (fderiv ℝ (p ∘ a) ∘ x)).linear (ContinuousLinearMap.inl ℝ Z W)).congr .rfl
  filter_upwards [ha,hb,hz] with i hi hj hk
  have he := (q.hasFDerivAt.comp (x i) (hj.hasFDerivAt.comp (x i) hi.hasFDerivAt)).fderiv
  have hh : fderiv ℝ (q ∘ b ∘ a) (x i) = 0 := (hk.fderiv_eq).trans (fderiv_const_apply _)
  rw [hh] at he
  exact ContinuousLinearMap.ext fun v =>
    Prod.ext (DFunLike.congr_fun (p.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv v) (DFunLike.congr_fun he v)

theorem post_equiv (Q : E ≃L[ℝ] H) (h : Controls L (fderiv ℝ a ∘ x) (fun _ => ContinuousLinearMap.id ℝ V))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) :
    Controls L (fderiv ℝ (Q ∘ a) ∘ x) (fun _ => ContinuousLinearMap.id ℝ V) := by
  let J := fderiv ℝ (Q ∘ a) ∘ x
  refine (((Controls.refl J).linear Q.symm.toContinuousLinearMap).congr .rfl ?_).trans h
  filter_upwards [ha] with i hi
  dsimp only [J,comp_apply]
  rw [(Q.hasFDerivAt.comp _ hi.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.ext fun v => Q.symm_apply_apply _

end Controls
end Hilbert16.Insertion
