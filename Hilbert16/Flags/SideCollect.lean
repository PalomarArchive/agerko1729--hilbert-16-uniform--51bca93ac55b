module

public import Hilbert16.Flags.SideRelease

@[expose] public section

/-! Locally finite release at all nodes, including the
infinitely many analytic coefficients in a Gevrey row. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α I : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {i : Fin (n+1)} {h : q+1 ≤ n+1} {D : I → Tree n Y (q+1)} {F : Point n Y → ℂ}

lemma sideTail_collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) {d : ℝ} {s : Finset I}
    (hs : Q.index d ⊆ s) :
    sideTail i (Q.collect F) d = F - ∑ t ∈ s,(D t).root + ∑ t ∈ s,sideTail i (D t) d := by
  have he (x : ℝ) (hx : x ∈ Q.parents.cut d) :
      sidePiece i (Q.collect F) x = ∑ t ∈ s,sidePiece i (D t) x := by
    change Expansion.weight (coord i) (-x) * (Q.children x).root = _
    rw [Q.children_root x s ((Q.mono_index (Support.mem_cut.mp hx).2).trans hs)
      (fun j => (hl j).unroll.1 x),Finset.mul_sum]
    rfl
  unfold sideTail
  rw [Finset.sum_sub_distrib,sub_add_sub_cancel]
  change F - ∑ x ∈ Q.parents.cut d, sidePiece i (Q.collect F) x = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  refine Finset.sum_subset (Q.cut_subset t d) fun x hx hn => ?_
  have hu : x ∉ (D t).support.set := fun ht => hn (Support.mem_cut.mpr ⟨ht,(Support.mem_cut.mp hx).2⟩)
  rw [sidePiece,(hl t).unroll.1 _ hu,Tree.zero_root,mul_zero]

theorem SideFit.collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) (hh : ∀ t, L.SideFit bg J (D t) i)
    (hp : ∀ d, ∃ s, Q.index d ⊆ s ∧ Expansion.Estimate (L.sideFilter bg J i) (height i)
      (F - ∑ u ∈ s,(D u).root) d) : L.SideFit bg J (Q.collect F) i := by
  refine SideFit.make fun d => ?_
  obtain ⟨s,hs,hp⟩ := hp d
  rw [sideTail_collect Q hl hs]
  exact hp.add (Expansion.Estimate.sum fun u _ => (hh u).transition d)

theorem SideTree.collect (Q : Tree.Local D) (hl : ∀ t, (D t).Legal J) (hh : ∀ t, L.SideTree bg J (D t) h)
    (hp : ∀ K ⊆ J, IsCompact K → ∀ d, ∃ s, Q.index d ⊆ s ∧
      Expansion.Estimate (L.sideFilter bg K (top h)) (height (top h)) (F - ∑ u ∈ s,(D u).root) d) :
    L.SideTree bg J (Q.collect F) h :=
  ⟨fun K hk hc => SideFit.collect Q (fun u => (hl u).restrict hk) (fun u => (hh u).1 _ hk hc) (hp K hk hc),
    fun t => SideTree.sum _ (fun u _ => (hl u).unroll.2 t) (fun u _ => (hh u).2 t)⟩

namespace Model
variable [l.NeBot] (P : L.Model bg J)

theorem side_coefficient (v k : ℕ) : L.SideTree bg J (P.coefficient v k) (L.child P.r).isLt :=
  SideTree.generated _ _ _ _ fun _ hy u => analytic_rowFn _ _ _ P.rate (P.affine _ hy)
    (fun i => P.background i _ hy) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)

theorem side_released (v : ℕ) : L.SideTree bg J (P.released v) (L.child P.r).isLt := by
  let t := P.locally_finite v
  refine SideTree.collect t (P.coefficient_legal v) (P.side_coefficient v) fun K hk _ d => ?_
  have ht : ∀ᶠ N : ℕ in atTop, t.index d ⊆ Finset.range N :=
    (eventually_all_finset _).mpr fun k _ => (eventually_gt_atTop k).mono fun _ h => Finset.mem_range.mpr h
  obtain ⟨N,hN,C,hC⟩ := (ht.and (P.side_release v d)).exists
  exact ⟨Finset.range N,hN,C,hC.filter_mono (L.side_mono bg J _ hk)⟩

end Model
end Hilbert16.Flags.Layout

