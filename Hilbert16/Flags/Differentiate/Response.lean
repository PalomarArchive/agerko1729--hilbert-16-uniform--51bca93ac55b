module

public import Hilbert16.Flags.Differentiate.Row

@[expose] public section

/-! Closure of the receding transition law under ordinary
directional derivatives. No slope cutoff is consumed. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
include hc hJ

theorem BuiltAtoms.border (hd : BuiltAtoms h J D) : L.BorderTree y bg D h := by
  induction hd with
  | zero => exact BorderTree.zero h
  | atom e hg =>
    exact (certified_atom h e hg).near.borderTree (SideTree.atom L bg J h e hg.continuousOn) hJ hc
  | product h k hf hg => exact hf.product hg h.legal k.legal hc
  | plus h k hf hg => exact hf.plus hg h.legal k.legal
  | sum h hf => exact BorderTree.sum _ (fun i _ => (h i).legal) (fun i _ => hf i)

theorem BorderTree.differentiate (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J)
    (hd : L.BorderTree y bg D h) (hl : D.Legal J) (hf : L.FrozenTree M y bg D h) (v : ι → ℂ) :
    L.BorderTree y bg (L.differentiatedTree bg (0,v) D h) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side => differentiatedTree_transition hc hJ hl hf (hd.1 side) v,fun t => ?_⟩
    rw [differentiatedTree_next]
    split
    · have h₁ := ih (hd.2 t) (hl.unroll.2 t) (hf.2 t)
      have h₂ := L.velocityFactor_built bg (0,v) h hg t
      unfold speedBranch
      split
      · exact h₁
      refine h₁.plus (J:=J) ((h₂.border hc hJ).product (hd.2 t) h₂.legal (hl.unroll.2 t) hc) ?_ ?_
      · exact L.differentiatedTree_legal bg (0,v) _ hg (hl.unroll.2 t)
      exact h₂.legal.product (hl.unroll.2 t)
    exact BorderTree.zero _

end Hilbert16.Flags.Layout
