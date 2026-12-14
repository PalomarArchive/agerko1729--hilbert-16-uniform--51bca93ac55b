module

public import Hilbert16.Flags.Variations.TwoDiscs
public import Hilbert16.Flags.TrialInterface

@[expose] public section

/-! The displaced junction and the limiting vertical derivative
give the simple Taylor trial required by the scalar equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit Transfer Spectrum TrialSegment
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y (q+1)} {J : Set Y} {P : Panels n Y}
    {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {p : Junction n Y}
local notation "X" => Point n Y
local notation "U" => Complex.re ∘ p.phase

namespace Panels
variable {m : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n Y}
    {c s : p.ι → ℂ} {b : ℝ} {w : ℂ}

theorem DiscTrial.simple (h : P.DiscTrial J q v p m γ) (ht : Tendsto (insertChord c s) (zone p.l) m)
    (hs : Rate p.l (U) b s) (hi : (fun x => γ x (c x)) =ᶠ[p.l] p.after)
    (ho : {p with after := fun x => γ x (c x+s x)} ∈ P.casesAt q)
    (hf : ∀ a,Rate p.l (U) a (D.root ∘ p.before))
    (hg : ∀ a,Rate p.l (U) a ((D.next 0).root ∘ p.after)) (hw : w ≠ 0)
    (hu : Tendsto (v q (D.next 0).root ∘ uncurry γ) m (𝓝 w)) :
    (h.segment ht hs hi ho).simple D :=
  ⟨hf,hg,w,hw,hu.comp ht⟩
end Panels

namespace TrialSegment
variable {κ : Type} {l : Filter κ} {Z c : κ → ℂ} {r : κ → ℝ} {b : ℝ}

theorem shortStep_reaches (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (hr : ∀ᶠ x in l,‖c x‖ + Real.exp (-b*(Z x).re) ≤ r x) :
    ∀ᶠ a in atTop,Tendsto (insertChord c (shortStep Z a)) (zone l) (discs l r) := by
  filter_upwards [eventually_gt_atTop b] with a ha
  apply chord_discs
  filter_upwards [hr,shortStep_rate hz a b ha] with x hx hd
  exact ⟨(le_add_of_nonneg_right (Real.exp_nonneg _)).trans hx,
    (norm_add_le ..).trans ((add_le_add_right hd _).trans hx)⟩
end TrialSegment
end Hilbert16.Flags

