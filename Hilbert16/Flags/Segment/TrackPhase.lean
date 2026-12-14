module

public import Hilbert16.Flags.Segment.Tracks
public import Hilbert16.Flags.SidePhase

@[expose] public section

/-! The bounded phase changes in a motion may be measured
separately at each level. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

omit [Fintype ι] in
theorem Tracks.sidePhase {g : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (hg : ∀ i,T.Tracks i (g i)) : T.SidePhase (fun i => coord i ∘ g i) := by
  intro i
  have hv := ((hg i i le_rfl).mono_left (T.flank_le i 0)).norm
  rw [norm_zero] at hv
  refine ⟨1,?_⟩
  filter_upwards [hv.eventually_le_const one_pos] with x hx
  simpa only [Pi.sub_apply,norm_sub_rev] using hx

end Hilbert16.Flags.Layout.Moving
