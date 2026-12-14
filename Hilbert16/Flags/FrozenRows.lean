module

public import Hilbert16.Flags.SpanSamples
public import Hilbert16.Flags.FrozenAt

@[expose] public section

/-! Testing frozen formulas at receding targets. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n)

variable (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (A : ℝ)

def RowFreezes (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ)) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p →
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ r > 0,∃ K,∀ᶠ x in P.part A p i δ,L.FrozenAt bg i F S N r (jetPrice i (P.point x) (P.place x) K) (P.point x)

def FrozenRows (D : Tree n (ι → ℂ) (n+1)) :=
  ∀ i : Fin (n+1),∀ v : List ℝ,v.length+i.val = n →
    ∃ S,∀ᶠ a in atTop,L.RowFreezes bg y a i (D.rows v) S

end Hilbert16.Flags.Layout




