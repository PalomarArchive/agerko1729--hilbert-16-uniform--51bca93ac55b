module

public import Hilbert16.Flags.SeamSturdy

@[expose] public section

/-! All real-axis outputs with a fixed finite backstep. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (g : α → ℂ × (ι→ℂ) → ι→ℂ)

def axisPoint (x : (α × ℝ) × (ι → ℝ)) := L.jointPoint bg x.1.1 (output g x)

def axisFilter (y : ι→ℝ) := ⨆ B : ℝ,map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)

end Hilbert16.Flags.RealProfile
