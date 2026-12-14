module

public import Hilbert16.Flags.PositiveRing

@[expose] public section

/-! A field with no negative exponents in the current
layer is subexponential across each junction. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {P : Panels n Y} {f : Point n Y → ℂ} {p : Junction n Y}

theorem uncharged_slow (hp : p ∈ P.casesAt q) (hf : f ∈ P.uncharged J (q+1)) :
    Implicit.Rate p.l (Complex.re ∘ p.phase) 0 (f ∘ p.before) := by
  obtain ⟨D,hD,hd,rfl⟩ := hf
  intro a ha
  let d := a/2
  have he : D.support.cut d = ∅ := by
    ext t
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun ht => (show d < 0 by dsimp [d];linarith).not_ge ((hd ht.1).trans ht.2)
  have hh := hD.checked.2.1 p hp d
  simp only [he,Finset.sum_empty,sub_zero] at hh
  exact hh.absorb p.large (by unfold d;linarith)

end Panels

end Hilbert16.Flags
