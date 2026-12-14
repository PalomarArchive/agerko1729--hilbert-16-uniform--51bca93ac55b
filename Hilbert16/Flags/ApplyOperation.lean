module

public import Hilbert16.Flags.RawOperation

@[expose] public section

/-!
# Finite transitions for analytic operations

The compact range condition is imposed on the actual
arguments and successive zero children, on their respective
bands. All other children are treated by signed convolution.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated TrialSegment
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]

def CompactFeed (ord : β × ℂ → Y) (S : Set (I → ℂ)) :
    {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h =>
    (∃ K ⊆ S, IsCompact K ∧ ∀ᶠ x in T.points 0 (T.annulus (top h)), Tree.feed D (T.point ord x) ∈ K) ∧
      CompactFeed ord S (Tree.centers D) ((Nat.le_succ _).trans h)

variable {ord : β × ℂ → Y} {S : Set (I → ℂ)} {J K : Set Y}
  {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}
  [m.NeBot]

omit [DecidableEq I] in
theorem compact_feed {i : Fin (n+1)} (hi : q = i.val) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hl : ∀ j, (D j).Legal J)
    (hd : ∀ i,(D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.CompactFeed ord S D h) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ x in T.points 0 (T.collar i ε), Tree.feed D (T.point ord x) ∈ V := by
  cases q with
  | zero =>
    let g := Tree.tipFeed D
    have ha : ContinuousOn g K := fun _ hy => (Tree.analytic_tipFeed D hl _ (hk hy)).continuousAt.continuousWithinAt
    refine ⟨g '' K,image_subset_iff.mpr (fun _ hy => ht (hk hy)),ho.compact.image_of_continuousOn ha,?_⟩
    filter_upwards [ho.mem.filter_mono ((T.collar_zone i 0 he).trans (T.zone_le (Fin.zero_le _) 0))] with x hx
    rw [Tree.feed_tip D hd]
    exact mem_image_of_mem _ hx
  | succ q =>
    obtain ⟨V,hv,hc,hb⟩ := hc.1
    exact ⟨V,hv,hc,hb.filter_mono (T.collar_annulus_of (j := top h)
      (by change q ≤ i.val; omega) (by change i.val ≤ q+1; omega) 0 he)⟩

theorem fits_operation (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ j, (D j).Legal J) (hd : ∀ j, (D j).Clean) (hf : ∀ j, T.Fits ord (D j) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.CompactFeed ord S D h) (hF : AnalyticOnNhd ℂ F S) :
    T.Fits ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : T.Fits ord (D₀ j) ((Nat.le_succ _).trans h) := (hf j).unroll.2.1 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hh (w) : T.Rows J ord (Q w) h :=
      Rows.mixed (fun j => (hf j).rows (hl j))
        (Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w))
        (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) hk ho w
    let i := top h
    obtain ⟨M,hM,hm,hu⟩ := hc.1
    have hr : T.Regular i 0 (T.annulus i) (T.eval ord (F ∘ Tree.feed D)) :=
      PoleRegular.compose (fun j => (hf j).row.pole) hm hu (hF.mono hM)
    change T.Fits ord (hQ.collect (F ∘ Tree.feed D)) h
    refine (Rows.collect hQ hh ?_).fits hr.row_of
    intro d ε he
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀ ∘ T.point ord
    let z := fun x j => (D j).increment.root (T.point ord x)
    let g := T.points 0 (T.collar i ε)
    obtain ⟨V,hv,hc',hb⟩ := T.compact_feed (i := i) rfl he hk ho hl₀ hd₀ ht hc.2
    have hv' : Tendsto (T.re i) g atTop := (T.re_large _ _).mono_left (T.collar_zone i 0 he)
    have hz (j) : Expansion.Estimate g (T.re i) (fun x => z x j) (a/2) :=
      (((hf j).rows (hl j)).increment hk ho).gap (hgap j) (half_lt_self ha) he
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
