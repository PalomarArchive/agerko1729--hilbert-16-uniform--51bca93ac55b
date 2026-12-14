module

public import Hilbert16.Flags.MaskFormula
public import Hilbert16.Flags.Segment.Orders

@[expose] public section

/-! Sum and product estimates use the same cutoff list. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Indexed
variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {x : ι → X} {f g p q : ι → X → ℂ} {D : Budget l} {M : Masks l} {n : ℕ}

theorem Twin.mul (h : Twin D n x f p) (h' : Twin D n x g q) : Twin D n x (f*g) (p*q) := by
  have a := h.gap.mul D.large h'.live
  have b := h.frozen.mul D.large h'.gap
  rw [add_zero] at a
  rw [zero_add] at b
  refine ⟨by simpa only [zero_add] using h.live.mul D.large h'.live,
    by simpa only [zero_add] using h.frozen.mul D.large h'.frozen,?_⟩
  rw [show f*g-p*q=(f-p)*g+p*(g-q) by ring]
  exact a.add D.large b

theorem Masks.Pair.mul (h : M.Pair n x f p) (h' : M.Pair n x g q) : M.Pair n x (f*g) (p*q) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨d,hd,h'⟩ := h'
  exact ⟨min a d,lt_min ha hd,(h.allocation (min_le_left a d)).mul (h'.allocation (min_le_right a d))⟩

variable [NormedSpace ℂ X]

theorem Masks.Formula.add (h : M.Formula x f p) (h' : M.Formula x g q) : M.Formula x (f+g) (p+q) :=
  ⟨fun n => (h.pair n).add (h'.pair n),(h.hol.and h'.hol).mono fun _ h => h.1.add h.2,h.agree.add h'.agree⟩

theorem Masks.Formula.mul (h : M.Formula x f p) (h' : M.Formula x g q) : M.Formula x (f*g) (p*q) :=
  ⟨fun n => (h.pair n).mul (h'.pair n),(h.hol.and h'.hol).mono fun _ h => h.1.mul h.2,h.agree.mul h'.agree⟩

theorem Masks.Formula.constant (c : ℂ) : M.Formula x (fun _ _ => c) (fun _ _ => c) :=
  .pure (fun _ => ExpJets.const _ (ExpBound.const M.large c)) (.of_forall fun _ => analyticAt_const)

end Hilbert16.Flags.Response
