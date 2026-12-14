module

public import Hilbert16.Flags.Segment.Adapters
public import Hilbert16.Flags.Differentiate.Frozen
public import Hilbert16.Flags.SideTree

@[expose] public section

/-! Keep both the decreasing-width collar transitions and the
vanishing-margin side transitions at every level. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

def BorderTree (L : Layout f l n) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ) :
    {q : ℕ} → Tree n (ι→ℂ) q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ side,Support.Transitions (L.sampleBorder y bg (top h) side) (height (top h))
      D.root D.support (sidePiece (top h) D)) ∧ ∀ t,BorderTree L y bg (D.next t) ((Nat.le_succ _).trans h)

lemma NearTree.child {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1} (hd : L.NearTree bg J D h) (t : ℝ) :
    L.NearTree bg J (D.next t) ((Nat.le_succ _).trans h) := by
  obtain ⟨k,hk⟩ := hd.fits
  refine ⟨hd.legal.unroll.2 t,k,?_⟩
  filter_upwards [hk] with A hA β m _ B U p T ord K hi
  exact (hA T hi).2.1 t

theorem NearTree.borderTree [l.NeBot] (hd : L.NearTree bg J D h) (hs : L.SideTree bg J D h)
    (hJ : J ∈ 𝓝 (lift y)) (hc : L.FreezeContext M y bg) : L.BorderTree y bg D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side => ?_,fun t => ih (hd.child t) (hs.2 t)⟩
    cases side
    · exact hd.border hc.analytic hc.symm hJ
    obtain ⟨K,hK,hK',hKJ⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hJ)
    exact (hs.1 K (hKJ.trans interior_subset) hK).border hc.analytic hc.symm (mem_interior_iff_mem_nhds.mp hK')

open Expansion
lemma sideTail_sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) (q+1)}
    (hl : ∀ t ∈ s,(D t).Legal J) (i : Fin (n+1)) (d : ℝ) : sideTail i (Tree.sum s D) d = ∑ t ∈ s, sideTail i (D t) d := by
  unfold sideTail
  rw [Tree.sum_root,Finset.sum_sub_distrib]
  congr 1
  have hx (x : ℝ) : sidePiece i (Tree.sum s D) x = ∑ t ∈ s,sidePiece i (D t) x := by
    change weight (coord i) (-x) * (Tree.sum s fun t => (D t).next x).root = _
    rw [Tree.sum_root,Finset.mul_sum]
    rfl
  simp_rw [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  symm
  refine Finset.sum_subset (Support.cut_subset s (fun t => (D t).support) ht d) fun x hx he => ?_
  have hu : x ∉ (D t).support.set := fun hu => he (Support.mem_cut.mpr ⟨hu,(Support.mem_cut.mp hx).2⟩)
  rw [sidePiece,(hl t ht).unroll.1 _ hu,Tree.zero_root,mul_zero]

namespace BorderTree
attribute [local irreducible] sampleBorder

theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q}
    (hl : ∀ t ∈ s,(D t).Legal J) (hd : ∀ t ∈ s,L.BorderTree y bg (D t) h) :
    L.BorderTree y bg (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side d => ?_,fun t => ih (fun u hu => (hl u hu).unroll.2 t) (fun u hu => (hd u hu).2 t)⟩
    change Expansion.Estimate _ _ (sideTail _ _ d) d
    rw [sideTail_sum s hl]
    exact Expansion.Estimate.sum fun t ht => (hd t ht).1 side d

theorem plus (hd : L.BorderTree y bg D h) (he : L.BorderTree y bg E h) (hv : D.Legal J) (hw : E.Legal J) :
    L.BorderTree y bg (D.plus E) h := by
  unfold Tree.plus
  apply sum (J:=J) <;> intro t _ <;> cases t <;> assumption

theorem zero (h : q ≤ n+1) : L.BorderTree y bg 0 h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun _ d => ?_,fun _ => ih _⟩
    change Expansion.Estimate _ _ (0 - ∑ t ∈ (0:Support).cut d,_) _
    rw [Support.zero_cut,Finset.sum_empty,sub_zero]
    exact ⟨0,Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le⟩

theorem product [l.NeBot] (hd : L.BorderTree y bg D h) (he : L.BorderTree y bg E h) (hv : D.Legal J)
    (hw : E.Legal J) (hc : L.FreezeContext M y bg) : L.BorderTree y bg (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun side d => ?_,fun t => ?_⟩
    · have hh := ((sample_overlap (i:=top h) (side:=side) hc.analytic hc.symm).large (top h) le_rfl).eventually_ge_atTop 0
      rw [side_product_partial,Tree.product_root]
      exact (hd.1 side).product (he.1 side) ((hd.1 side).orders hh) ((he.1 side).orders hh) hh d
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2 _) (he.2 _) (hv.unroll.2 _) (hw.unroll.2 _))

end BorderTree
end Hilbert16.Flags.Layout
