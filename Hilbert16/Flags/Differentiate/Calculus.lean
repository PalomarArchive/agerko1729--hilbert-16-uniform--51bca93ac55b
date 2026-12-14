module

public import Hilbert16.Flags.FrozenRing
public import Hilbert16.Flags.Differentiate.Tree
public import Hilbert16.Flags.Freezing.Atom

@[expose] public section

/-! Algebra and directional differentiation of coefficient
systems preserve the common freezing threshold. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc

lemma FrozenOn.sense (hf : L.FrozenOn M y bg i F) (v : Point n (ι→ℂ)) :
    L.FrozenOn M y bg i (Response.sense L bg v F) := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨_,fun A hA => RowFreezes.sense hc.analytic hc.symm hc.fixed hA (hS A hA) v⟩

namespace FrozenTree

theorem zero (h : q ≤ n+1) : L.FrozenTree M y bg 0 h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FrozenOn.zero hc,fun _ => ih _⟩

theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q}
    (hd : ∀ t ∈ s,L.FrozenTree M y bg (D t) h) : L.FrozenTree M y bg (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨FrozenOn.sum hc _ (fun t ht => (hd t ht).1),fun t => ih (fun u hu => (hd u hu).2 t)⟩

theorem product (hd : L.FrozenTree M y bg D h) (he : L.FrozenTree M y bg E h) :
    L.FrozenTree M y bg (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hd.1.mul hc he.1,fun _ => sum hc _ (fun u _ => ih (hd.2 _) (he.2 _))⟩

theorem plus (hd : L.FrozenTree M y bg D h) (he : L.FrozenTree M y bg E h) :
    L.FrozenTree M y bg (D.plus E) h := by
  unfold Tree.plus
  apply sum hc
  intro t _;cases t <;> assumption

end FrozenTree

theorem BuiltAtoms.frozen (hJ : J ∈ 𝓝 (lift y)) (hd : BuiltAtoms h J D) : L.FrozenTree M y bg D h := by
  induction hd with
  | zero => exact FrozenTree.zero hc h
  | atom e hg =>
    have hf := FreezingOnTree.atom (L:=L) (bg:=bg) (show 0 < M by linarith [hc.fixed.large]) h e hg
    exact (hf.since 0).frozenTree hJ hc le_rfl
  | product _ _ hf hg => exact hf.product hc hg
  | plus _ _ hf hg => exact hf.plus hc hg
  | sum _ hf => exact FrozenTree.sum hc _ (fun i _ => hf i)

theorem FrozenTree.differentiate (hd : L.FrozenTree M y bg D h) (hJ : J ∈ 𝓝 (lift y))
    (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (v : Point n (ι→ℂ)) :
    L.FrozenTree M y bg (L.differentiatedTree bg v D h) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ?_⟩
    · rw [differentiatedTree_root];exact hd.1.sense hc v
    rw [differentiatedTree_next]
    split
    · have h₁ := ih (hd.2 t)
      have h₂ := (L.velocityFactor_built bg v h hg t).frozen hc hJ
      unfold speedBranch
      split
      · exact h₁
      exact h₁.plus hc (h₂.product hc (hd.2 t))
    exact FrozenTree.zero hc _

end Hilbert16.Flags.Layout
