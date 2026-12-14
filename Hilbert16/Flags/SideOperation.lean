module

public import Hilbert16.Flags.SideFeed
public import Hilbert16.Flags.SideFamily

@[expose] public section

/-! All finite transitions for analytic operations up to the
moving sides, recursively at every coefficient. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated TrialSegment
variable {α : Type*} {Y I : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {S : Set (I → ℂ)} {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}

theorem SideTree.operation (hl : ∀ i, (D i).Legal J) (hd : ∀ i, (D i).Clean) (hf : ∀ i, L.SideTree bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : L.SideFeed bg J S D h) (hF : AnalyticOnNhd ℂ F S) :
    L.SideTree bg J (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : L.SideTree bg J (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hv (w) : (H w).Legal J := Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w)
    let i := top h
    have hh (w) : L.SideTree bg J (Q w) h := by
      refine SideTree.mixed hf hl (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) (hv w) ?_ w
      intro K hk hK
      obtain ⟨M,hM,hm,hu⟩ := hc.1 K hk hK
      obtain ⟨C,hC⟩ := hm.exists_bound_of_continuousOn ((analytic_divided hF w).continuousOn.mono hM)
      rw [Tree.operation_root]
      exact .bounded (hu.mono fun _ h => hC _ h) ((L.side_large bg K i le_rfl).eventually_ge_atTop 0)
    change L.SideTree bg J (hQ.collect (F ∘ Tree.feed D)) h
    refine SideTree.collect hQ (fun w => Tree.legal_mixed _ hl (hv w) w) hh ?_
    intro K hk hK d
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀
    let z := fun x j => (D j).increment.root x
    let g := L.sideFilter bg K i
    obtain ⟨V,hv,hc',hb⟩ := hc.1 K hk hK
    have hv' : Tendsto (height i) g atTop := L.side_large bg K i le_rfl
    have hz (j) : Expansion.Estimate g (height i) (fun x => z x j) (a/2) :=
      (((hf j).increment (hl j)).1 K hk hK).gap (hgap j) (half_lt_self ha)
    have hs := taylor_estimate (b := b) (z := z) hv' hc' (hF.mono hv) hb (half_pos ha) hz hN'
    have he₀ (x) : b x + z x = Tree.feed D x := by
      ext j
      exact add_sub_cancel _ _
    have he₁ (x) : taylor F (b x) (z x) N = (∑ w ∈ short I N, (Q w).root) x := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Q,Tree.terms,Tree.mixed_root,H,Tree.operation_root,comp_apply]
      rfl
    simp only [he₀,he₁] at hs
    exact hs

theorem SideTree.apply [NormedSpace ℝ Y] {D : I → Tree n Y (n+1)}
    (hd : ∀ i, L.Family bg J (D i)) (hs : ∀ i, L.SideTree bg J (D i) le_rfl)
    (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.SideTree bg J (Tree.operation D (fun i => (hd i).clean) F) le_rfl := by
  let S := {u | AnalyticAt ℂ F u}
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have hl := fun i => (hd i).tree.legal
  exact operation hl _ hs ht
    (side_feed (fun i => (hd i).clean) hl (eventually_all.mpr fun i => (hd i).concentrates) ht (isOpen_analyticAt ℂ F)) (fun _ h => h)

end Hilbert16.Flags.Layout
