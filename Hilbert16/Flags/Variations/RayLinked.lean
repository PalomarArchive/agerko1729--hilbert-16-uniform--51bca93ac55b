module

public import Hilbert16.Flags.Variations.FibreLinked
public import Hilbert16.Flags.Intrinsic.RaySet

@[expose] public section

/-! Ordinary proximity on anchored families is insensitive
to delay of the testing domain. -/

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

namespace RaySet
variable (P : L.RaySet bg y)
def Linked := P.T.Linked bg P.X

variable {P}
omit [l.NeBot] in
theorem Linked.delay (h : P.Linked) (d : ℕ) : (P.delay d).Linked := by
  intro i hi
  change L.ExponentialGap bg i (P.X (i.val+1)) (P.X i.val) ((P.T.delay d).flank i 0)
  rw [P.T.delay_flank,add_zero]
  exact (h i hi).mono (P.T.flank_later i (Nat.zero_le _))

end RaySet
end Hilbert16.Flags.Layout

