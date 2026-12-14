module

public import Hilbert16.Flags.NearWords

@[expose] public section

/-! Analytic substitution with smaller admissible collars
and active intermediate bands. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated TrialSegment
variable {α : Type*} {β Y I : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]
  {ord : β × ℂ → Y} {J K : Set Y} {S : Set (I → ℂ)} {h : q ≤ n+1}
  {D : I → Tree n Y q} {F : (I → ℂ) → ℂ}

theorem near_operation (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ j, (D j).Legal J) (hd : ∀ j, (D j).Clean) (hf : ∀ j, T.NearFits ord (D j) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.ActiveFeed ord S D h) (hF : AnalyticOnNhd ℂ F S) :
    T.NearFits ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : T.NearFits ord (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2.1 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hh (w) : T.NearRows J ord (Q w) h :=
      NearRows.mixed (fun j => (hf j).rows (hl j))
        (Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w))
        (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) hk ho w
    let i := top h
    obtain ⟨M,hM,hm,hu⟩ := hc.1
    have hr : T.NearRow i (T.eval ord (F ∘ Tree.feed D)) := by
      filter_upwards [eventually_all.mpr (fun j => (hf j).1),hu] with δ hs ht
      have he := PoleRegular.compose (fun j => (hs j).pole) hm ht (hF.mono hM)
      exact ⟨he.pole,fun _ => he.growth⟩
    change T.NearFits ord (hQ.collect (F ∘ Tree.feed D)) h
    refine (NearRows.collect hQ hh ?_).fits hr
    intro d
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀ ∘ T.point ord
    let z := fun x j => (D j).increment.root (T.point ord x)
    let g := T.narrow i 0
    obtain ⟨V,hv,hc',hb⟩ := ActiveFeed.child (h := h) hc.2 hk ho hd₀ hl₀ ht
    have hv' : Tendsto (T.re i) g atTop := T.narrow_large _ _
    have hz (j) : Expansion.Estimate g (T.re i) (fun x => z x j) (a/2) :=
      (((hf j).rows (hl j)).increment hk ho).gap (hgap j) (half_lt_self ha)
    have hs := taylor_estimate (b := b) (z := z) hv' hc' (hF.mono hv)
      hb (half_pos ha) hz hN'
    have he₀ (x) : b x + z x = Tree.feed D (T.point ord x) := by
      ext j
      exact add_sub_cancel _ _
    have he₁ (x) : taylor F (b x) (z x) N = (∑ w ∈ short I N, T.eval ord (Q w).root) x := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Q,Tree.terms,eval,Tree.mixed_root,H,Tree.operation_root,comp_apply]
      rfl
    simp only [he₀,he₁] at hs
    exact hs

end Hilbert16.Flags.Layout.Moving
