module

public import Hilbert16.Flags.Differentiate.Word
public import Hilbert16.Flags.Differentiate.Response
public import Hilbert16.Flags.Differentiate.Calculus

@[expose] public section

/-! Mixed derivatives in the independent ordinary coordinates
preserve both receding transition estimates and the fixed
threshold of the original tree. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

structure TargetTree (L : Layout f l n) (M : ℝ) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (J : Set (ι→ℂ)) (D : Tree n (ι→ℂ) q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  border : L.BorderTree y bg D h
  frozen : L.FrozenTree M y bg D h

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
include hc hJ

theorem NearTree.targetTree {k : ℕ} (hd : L.NearTree bg J D h) (hs : L.SideTree bg J D h)
    (hf : L.FreezingSinceTree k A bg J D h) (ha : A ≤ M) : L.TargetTree M y bg J D h :=
  ⟨hd.legal,hd.borderTree hs hJ hc,hf.frozenTree hJ hc ha⟩

theorem BuiltAtoms.targetTree (hd : BuiltAtoms h J D) : L.TargetTree M y bg J D h :=
  ⟨hd.legal,hd.border hc hJ,hd.frozen hc hJ⟩

namespace TargetTree

omit hJ in
theorem product (hd : L.TargetTree M y bg J D h) (he : L.TargetTree M y bg J E h) :
    L.TargetTree M y bg J (D.product E) h :=
  ⟨hd.legal.product he.legal,hd.border.product he.border hd.legal he.legal hc,hd.frozen.product hc he.frozen⟩

omit hJ in
theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q} (hd : ∀ i ∈ s,L.TargetTree M y bg J (D i) h) :
    L.TargetTree M y bg J (Tree.sum s D) h :=
  ⟨Tree.legal_sum s (fun i hi => (hd i hi).legal),BorderTree.sum s (fun i hi => (hd i hi).legal)
    (fun i hi => (hd i hi).border),FrozenTree.sum hc s (fun i hi => (hd i hi).frozen)⟩

omit hJ in
theorem plus (hd : L.TargetTree M y bg J D h) (he : L.TargetTree M y bg J E h) :
    L.TargetTree M y bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum hc
  intro j _;cases j <;> assumption

variable (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J)
include hg

theorem differentiate (hd : L.TargetTree M y bg J D h) (v : ι→ℂ) :
    L.TargetTree M y bg J (L.differentiatedTree bg (0,v) D h) h :=
  ⟨L.differentiatedTree_legal bg (0,v) h hg hd.legal,hd.border.differentiate hc hJ hg hd.legal hd.frozen v,
    hd.frozen.differentiate hc hJ hg (0,v)⟩

theorem partialTree [DecidableEq ι] (hd : L.TargetTree M y bg J D h) (u : List ι) :
    L.TargetTree M y bg J (L.partialTree bg D h u) h := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact ih.differentiate hc hJ hg (Pi.single i 1)

end TargetTree
end Hilbert16.Flags.Layout
