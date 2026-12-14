module

public import Hilbert16.Flags.ActiveFeed

@[expose] public section

/-! Auxiliary Taylor words on arbitrarily narrow collars. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D E : Tree n Y (q+1)}

structure NearRows (T : L.Moving m A B U p drift) (J : Set Y) (ord : β × ℂ → Y)
    (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) : Prop where
  legal : D.Legal J
  child : ∀ t, T.NearFits ord (D.next t) ((Nat.le_succ _).trans h)
  cut : ∀ d,
    Expansion.Estimate (T.narrow (top h) 0) (T.re (top h))
      (T.eval ord D.root - T.partialSum ord (top h) (D.support.cut d) D.next) d

lemma NearFits.rows (hf : T.NearFits ord D h) (hl : D.Legal J) : T.NearRows J ord D h := ⟨hl,hf.2.1,hf.2.2⟩

lemma NearRows.fits (hd : T.NearRows J ord D h) (hr : T.NearRow (top h) (T.eval ord D.root)) :
    T.NearFits ord D h := ⟨hr,hd.child,hd.cut⟩

variable [m.NeBot]

lemma child_narrow {C : Tree n Y q} (hc : T.NearFits ord C ((Nat.le_succ _).trans h))
    (hl : C.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    Expansion.Subexponential (T.narrow (top h) 0) (T.re (top h)) (T.eval ord C.root) := by
  intro a ha
  refine T.narrow_estimate (by linarith : -a < -(a/2)) ?_
  cases q with
  | zero =>
    have hh : T.Fits ord C ((Nat.le_succ _).trans h) := by cases C; trivial
    filter_upwards [tiny] with ε he
    exact (T.child_subexp (hq := h) hh hl hk ho he) _ (half_pos ha)
  | succ q =>
    have hi : top h ≠ 0 := by intro e; have he := congrArg Fin.val e; simp [top] at he
    filter_upwards [NearRow.lower (i := top h) hc.1 hi 0] with ε he
    exact he _ (half_pos ha)

lemma NearRows.product (hd : T.NearRows J ord D h) (he : T.NearRows J ord E h) : T.NearRows J ord (D.product E) h :=
  ⟨hd.legal.product he.legal,fun _ => NearFits.sum _ (fun _ _ => (hd.legal.unroll.2 _).product (he.legal.unroll.2 _))
    (fun _ _ => (hd.child _).product (he.child _) (hd.legal.unroll.2 _) (he.legal.unroll.2 _)),
    NearCut.product hd.cut he.cut⟩

theorem NearRows.collect {I : Type*} {Q : I → Tree n Y (q+1)} {V : Point n Y → ℂ}
    (hc : Tree.Local Q) (hd : ∀ u, T.NearRows J ord (Q u) h)
    (he : ∀ d, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.narrow (top h) 0) (T.re (top h))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (Q u).root) d) :
    T.NearRows J ord (hc.collect V) h where
  legal := hc.legal_collect (fun u => (hd u).legal)
  child t := NearFits.sum _ (fun i _ => (hd i).legal.unroll.2 t) (fun i _ => (hd i).child t)
  cut d := by
    obtain ⟨s,hs,hb⟩ := he d
    change Expansion.Estimate _ _ (T.eval ord V - T.partialSum ord _ (hc.parents.cut d) hc.children) d
    rw [T.partialSum_collect s (D := Q) (fun i _ => hc.cut_subset i d)
      (fun i _ => (hd i).legal.unroll.1) (fun t ht => hc.children_root t s
        ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hd i).legal.unroll.1 t))]
    have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hd i).cut d)
    rw [Finset.sum_sub_distrib] at ht
    simpa only [sub_add_sub_cancel] using hb.add ht

theorem NearRows.lift {H : Tree n Y q} (hl : H.Legal J) (hh : T.NearFits ord H ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.NearRows J ord H.lift h where
  legal := hl.lift
  child t := by
    change T.NearFits ord (if t=0 then H else 0) _
    split <;> first | exact hh | exact (T.fits_zero _ _).near
  cut d := by
    rw [partial_lift]
    change Expansion.Estimate _ _ (T.eval ord H.root - _) _
    split
    · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    rename_i hd
    rw [sub_zero]
    exact Expansion.Estimate.of_subexponential (child_narrow hh hl hk ho) (lt_of_not_ge hd)

theorem NearRows.increment (hd : T.NearRows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    T.NearRows J ord D.increment h where
  legal := hd.legal.increment
  child t := by
    change T.NearFits ord (if t=0 then 0 else D.next t) _
    split <;> first | exact hd.child _ | exact (T.fits_zero _ _).near
  cut d := by
    rw [partial_increment T hd.legal]
    have hh := (hd.cut d).sub ((NearRows.lift (hd.legal.unroll.2 0) (hd.child 0) hk ho).cut d)
    rw [sub_sub_sub_comm] at hh
    exact hh

variable {I : Type}

theorem NearRows.mixed {D : I → Tree n Y (q+1)} {C : Tree n Y q} (hd : ∀ i, T.NearRows J ord (D i) h)
    (hC : C.Legal J) (hc : T.NearFits ord C ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (w : List I) : T.NearRows J ord (Tree.mixed D C w) h := by
  induction w with
  | nil => exact NearRows.lift hC hc hk ho
  | cons i _ ih => exact ((hd i).increment hk ho).product ih

omit [m.NeBot] in
theorem NearRows.gap {C : Tree n Y (q+1)} (hd : T.NearRows J ord C h)
    {a d : ℝ} (ha : a ∈ lowerBounds C.support.set) (hb : d < a) :
    Expansion.Estimate (T.narrow (top h) 0) (T.re (top h)) (T.eval ord C.root) d := by
  have hz : C.support.cut d = ∅ := by
    ext u
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa [hz,partialSum] using hd.cut d

end Hilbert16.Flags.Layout.Moving
