module

public import Hilbert16.Flags.Variations.Views

@[expose] public section

/-! Once a chord stays boundedly close in height to the
original transition, both site costs can use that height. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

variable {u : β → Point n (ι→ℂ)} {V : β → ℝ} {k : Fin (n+1)} {R : L.Register bg y}
local notation "t" => (recoveredPlace ∘ u)
local notation "U" => (height i ∘ u)
include hc

theorem Register.Views.costs (h : R.Views i k u m) (hv : Tendsto V m atTop)
    (hh : CostsAtMost m U V) (hh' : CostsAtMost m V U) :
    ∃ H : Site L k u t m, Active H bg (lift y) ∧ H.masks.Surplus V ∧
      CostsAtMost m H.masks.V V ∧ (k < i → CostsLess m H.masks.V V) := by
  have hk : k=i ∨ k=prev i := by
    rcases h.adjacent with hk|hk
    · exact .inl hk
    right;apply Fin.ext;change k.val=i.val-1;omega
  obtain ⟨s,hs⟩ := h.border
  obtain ⟨H,ha⟩ := hc.border_active hk hs
  have ht : Rate m U 0 (fun x => |(t x).im|⁻¹) :=
    fun _ h => hs.eventually ((hc.recovered_height i s).1 _ h)
  obtain ⟨hr,he,hu⟩ := border_costs hc.analytic hc.symm hs ht ha h.adjacent
    (fun _ _ => ⟨0,.of_forall (fun _ => by simp)⟩)
  refine ⟨H,ha,hr.down hv hh',?_,fun hi => (hu hi).up hh⟩
  obtain ⟨a,ha,he⟩ := he
  obtain ⟨b,hb,hh⟩ := hh
  refine ⟨a*b,mul_pos ha hb,?_⟩
  filter_upwards [he,hh] with x he hh
  exact he.trans ((mul_le_mul_of_nonneg_left hh ha.le).trans_eq (mul_assoc ..).symm)

theorem Register.Views.costs_of_close (h : R.Views i k u m) (hv : Tendsto V m atTop)
    (hh : ∃ C,∀ᶠ x in m,|U x-V x| ≤ C) :
    ∃ H : Site L k u t m, Active H bg (lift y) ∧ H.masks.Surplus V ∧
      CostsAtMost m H.masks.V V ∧ (k < i → CostsLess m H.masks.V V) := by
  obtain ⟨s,hs⟩ := h.border
  have ht := ((sample_overlap hc.analytic hc.symm).pull hs).large i le_rfl
  obtain ⟨c,hh⟩ := hh
  refine h.costs hc hv (.of_close hv (b:=c) ?_) (.of_close ht (b:=c) ?_)
  · exact hh.mono fun x h => by linarith [le_of_abs_le h]
  exact hh.mono fun x h => by linarith [neg_le_of_abs_le h]

end Hilbert16.Flags.Layout
