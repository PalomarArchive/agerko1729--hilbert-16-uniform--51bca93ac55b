module

public import Hilbert16.Insertion.DampedJets
public import Hilbert16.Insertion.RawBound

@[expose] public section

/-! # A square with bounded jets gains one order of negligible derivatives -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {ι : Type*} {l : Filter ι} {L : Floor l}
  {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ι → V} {k : ℕ}

theorem Core.self_jet [CompleteSpace E] {m : Filter V} {f : V → E} (h : Core m f)
    (ht : Tendsto p l m) (k : ℕ) : Paired L p p k f := by
  induction k generalizing E with
  | zero =>
    obtain ⟨_,hv⟩ := h.value
    exact ⟨Floor.moderate_of_bounded (ht.eventually hv),Floor.negligible_of_zero (.of_forall fun _ => sub_self _)⟩
  | succ k ih =>
    have ha := (ht.eventually h.analytic).mono fun _ hv => hv.eventually_analyticAt.mono fun _ hz => hz.differentiableAt
    exact ⟨(ih h).value,ha,ha,ih h.diff⟩

namespace Vanishes
variable {f g : V → ℝ} (h : Vanishes L p k f)
include h

theorem multiply (hv : Paired L p p k g) : Vanishes L p k (f*g) := by
  have hu := h.bilin hv (ContinuousLinearMap.mul ℝ ℝ)
  refine hu.congr (.of_forall fun _ => .rfl) (.of_forall fun _ => .of_forall fun _ => zero_mul _)

theorem square (hv : Paired L p p (k+1) f) : Vanishes L p (k+1) (f*f) := by
  have he := h.bilin hv.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ)
  refine Jets.construct (h.multiply hv.lower).value ?_ ?_ (he.add he)
  · exact hv.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.mul hz.hasFDerivAt
  refine .of_forall fun _ => .of_forall fun z => ?_
  change HasFDerivAt (fun _ : V => (0:ℝ)) ((0:ℝ) • fderiv ℝ f z+(0:ℝ) • fderiv ℝ f z) z
  rw [zero_smul,add_zero]
  exact hasFDerivAt_const _ _

end Vanishes
end Hilbert16.Insertion

