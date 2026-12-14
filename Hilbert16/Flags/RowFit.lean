module

public import Hilbert16.Flags.BandTaylor

@[expose] public section

/-!
# Transitions on the collar

Intermediate Taylor words only need estimates on the collar.
Their children are controlled on the full lower bands. The
new analytic operation gets its own regularity
estimate from the chain rule.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D E : Tree n Y (q+1)}

structure Rows (T : L.Moving m A B U p drift) (J : Set Y) (ord : β × ℂ → Y)
    (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) : Prop where
  legal : D.Legal J
  child : ∀ t, T.Fits ord (D.next t) ((Nat.le_succ _).trans h)
  cut : ∀ d ε, ε ∈ Ioc (0:ℝ) 1 →
    Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (T.eval ord D.root - T.partialSum ord (top h) (D.support.cut d) D.next) d

theorem Fits.rows (hf : T.Fits ord D h) (hl : D.Legal J) : T.Rows J ord D h :=
  ⟨hl,hf.unroll.2.1,hf.unroll.2.2⟩

theorem Rows.fits (hd : T.Rows J ord D h) (hr : T.RowRegular (top h) (T.eval ord D.root)) :
    T.Fits ord D h := by
  rw [← D.step_eta]
  exact ⟨hr,hd.child,hd.cut⟩

variable [m.NeBot] {ε : ℝ}

theorem Rows.orders (hd : T.Rows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Support.Orders (T.points 0 (T.collar (top h) ε)) (T.re (top h)) D.support
      (T.piece ord (top h) D) := by
  intro t _ a ha
  have hs := T.child_subexp (hq := h) (hd.child t) (hd.legal.unroll.2 t) hk ho he
  have hh : Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (Expansion.weight (T.Z (top h)) (-t)) t := Expansion.weight_bound (.of_forall fun _ => le_rfl)
  rw [piece,mul_comm]
  exact hh.mul_subexponential hs ha

theorem Rows.product (hd : T.Rows J ord D h) (he : T.Rows J ord E h)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.Rows J ord (D.product E) h where
  legal := hd.legal.product he.legal
  child t := T.fits_sum _ (J := J) (fun _ _ => (hd.legal.unroll.2 _).product (he.legal.unroll.2 _))
    (fun _ _ => T.fits_product hk ho (hd.legal.unroll.2 _) (he.legal.unroll.2 _) (hd.child _) (he.child _))
  cut d ε hε := by
    rw [product_partial,Tree.product_root]
    exact Support.Transitions.product (fun r => hd.cut r ε hε) (fun r => he.cut r ε hε)
      (hd.orders hk ho hε) (he.orders hk ho hε)
      (((T.re_large _ 0).eventually_ge_atTop 0).filter_mono (T.collar_zone _ 0 hε)) d

theorem Rows.collect {I : Type*} {Q : I → Tree n Y (q+1)} {V : Point n Y → ℂ}
    (hc : Tree.Local Q) (hd : ∀ u, T.Rows J ord (Q u) h)
    (he : ∀ d ε, ε ∈ Ioc (0:ℝ) 1 → ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (Q u).root) d) :
    T.Rows J ord (hc.collect V) h where
  legal := hc.legal_collect (fun u => (hd u).legal)
  child t := T.fits_sum _ (fun i _ => (hd i).legal.unroll.2 t) (fun i _ => (hd i).child t)
  cut d ε hh := by
    obtain ⟨s,hs,hb⟩ := he d ε hh
    change Expansion.Estimate _ _ (T.eval ord V - T.partialSum ord _ (hc.parents.cut d) hc.children) d
    rw [T.partialSum_collect s (D := Q) (fun i _ => hc.cut_subset i d)
      (fun i _ => (hd i).legal.unroll.1) (fun t ht => hc.children_root t s
        ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hd i).legal.unroll.1 t))]
    have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hd i).cut d ε hh)
    rw [Finset.sum_sub_distrib] at ht
    simpa only [sub_add_sub_cancel] using hb.add ht

end Hilbert16.Flags.Layout.Moving
