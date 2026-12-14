module

public import Hilbert16.Flags.Freezing.SinceTree

@[expose] public section

/-! Analytic substitution while keeping one threshold and one delay
for the complete coefficient tree. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

open Generated
variable {k : ℕ} {V : Set (ι → ℂ)} {D : ι → Tree n Y q} {h : q ≤ n+1} {g : (ι → ℂ) → ℂ}

def FreezeFeed (L : Layout f l n) (k : ℕ) (M : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (V : Set (ι → ℂ)) (D : ι → Tree n Y q) (h : q ≤ n+1) :=
  ∀ A ≥ M,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → (T.delay k).ActiveFeed ord V D h

omit [NormedSpace ℝ Y] [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Moving.CompactFeed.active {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hc : T.CompactFeed ord V D h) : T.ActiveFeed ord V D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨K,hk,ht,hh⟩ := hc.1
    exact ⟨⟨K,hk,ht,(TestPath.small_parameters one_pos).mono fun e he =>
      hh.filter_mono (T.active_annulus _ _ he)⟩,ih hc.2⟩

omit [NormedSpace ℝ Y] [Fintype ι] in
lemma FreezeFeed.of_compact (hc : ∀ A ≥ M,L.CompactAll A bg J V D h) : L.FreezeFeed 0 M bg J V D h := by
  intro A ha β m _ B U p T ord K ho
  rw [T.delay_zero]
  exact (hc A ha T ho).active

omit [NormedSpace ℝ Y] in
lemma FreezeFeed.operator {D : ι → Tree n Y (q+1)} {h : q+1 ≤ n+1}
    (hc : L.FreezeFeed k M bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.SinceOp k M bg J (top h) (fun j => (D j).root) g := by
  intro A hA β m _ B U p T ord K ho
  obtain ⟨K,hk,ht,hh⟩ := (hc A hA T ho).1
  let i := top h
  filter_upwards [hh] with e hh N C _
  obtain ⟨W,hW⟩ := JetOperator.compact ht (hg.mono hk) N
  refine ⟨|W|,?_⟩
  rw [T.delay_points,add_zero] at hh
  filter_upwards [hh,((T.re_large i k).eventually_ge_atTop 0).filter_mono (T.active_zone i e k)] with x hx hv _
  exact (hW _ hx).enlarge (jet_const_cost (by linarith [costHeight_nonneg i x.2]) W)

variable [DecidableEq ι]
theorem FreezingSinceTree.operation (hd : ∀ j,(D j).Clean) (hf : ∀ j,L.FreezingSinceTree k M bg J (D j) h)
    (hc : L.FreezeFeed k M bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.FreezingSinceTree k M bg J (Tree.operation D hd g) h := by
  induction q generalizing g with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : L.FreezingSinceTree k M bg J (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2 0
    have hc₀ : L.FreezeFeed k M bg J V D₀ ((Nat.le_succ _).trans h) :=
      fun A hA _ _ _ _ _ _ T _ _ ho => (hc A hA T ho).2
    let H := fun w => Tree.operation D₀ hd₀ (divided g w)
    let Q := Tree.local_terms D H hd
    change L.FreezingSinceTree k M bg J (Q.collect (g ∘ Tree.feed D)) h
    exact collect Q (FreezingSince.apply (fun j => (hf j).1) (hc.operator hg))
      (fun w t => mixed_children hf (ih hd₀ hf₀ hc₀ (analytic_divided hg w)) w t)

theorem FreezingOnTree.operation (hd : ∀ j,(D j).Clean) (hf : ∀ j,L.FreezingOnTree M bg J (D j) h)
    (hc : ∀ A ≥ M,L.CompactAll A bg J V D h) (hg : AnalyticOnNhd ℂ g V) :
    L.FreezingOnTree M bg J (Tree.operation D hd g) h :=
  (FreezingSinceTree.operation hd (fun j => (hf j).since 0) (.of_compact hc) hg).on

variable {D : ι → Tree n Y (n+1)}

theorem FreezingOnTree.apply (hd : ∀ j,L.Family bg J (D j))
    (hf : ∀ j,∃ M,L.FreezingOnTree M bg J (D j) le_rfl) (hg : ∀ y ∈ J,AnalyticAt ℂ g (Tree.tipFeed D y)) :
    ∃ M,L.FreezingOnTree M bg J (Tree.operation D (fun j => (hd j).clean) g) le_rfl := by
  let V := {x | AnalyticAt ℂ g x}
  have ht : MapsTo (Tree.tipFeed D) J V := hg
  have hh : ∀ᶠ A in atTop,∀ j,L.FreezingOnTree A bg J (D j) le_rfl := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨M,hM⟩ := hf j
    exact (eventually_ge_atTop M).mono (fun _ h => hM.larger h)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hh.and (eventually_all.mpr fun j => (hd j).concentrates))
  refine ⟨M,operation _ (hM M le_rfl).1 (V := V) (fun A hA => ?_) (fun _ h => h)⟩
  exact ConcentratesAll.compact (hM A hA).2 (fun j => (hd j).tree.legal) ht (isOpen_analyticAt ℂ g)

theorem FreezingSinceTree.apply (hd : ∀ j,L.Development bg J (D j)) (he : ∀ j,(D j).Clean)
    (hf : ∀ j,∃ k M,L.FreezingSinceTree k M bg J (D j) le_rfl)
    (hj : IsCompact J) (hg : ∀ y ∈ J,AnalyticAt ℂ g (Tree.tipFeed D y)) :
    ∃ k M,L.FreezingSinceTree k M bg J (Tree.operation D he g) le_rfl := by
  let V := {x | AnalyticAt ℂ g x}
  have ht : MapsTo (Tree.tipFeed D) J V := hg
  obtain ⟨d,hs⟩ := common_delay (H := fun i k A => L.LimitAll k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => LimitAll.later h hu) (fun i => (hd i).recovers (he i) hj)
  obtain ⟨k,hk⟩ := common_delay (H := fun i k A => L.FreezingSinceTree k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => h.later hu) (fun i => by
      obtain ⟨j,a,h⟩ := hf i
      exact ⟨j,(eventually_ge_atTop a).mono fun _ ha => h.larger ha⟩)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hk.and hs)
  refine ⟨max k d,M,operation he (fun j => ((hM M le_rfl).1 j).later (le_max_left k d))
    (V := V) ?_ (fun _ h => h)⟩
  intro A hA β m _ B U p T ord K ho
  have h (j) : (T.delay (max k d)).ActiveLimit ord 0 (D j) le_rfl :=
    Moving.activeLimit_delay.mpr (((hM A hA).2 j T ho).later (le_max_right k d))
  exact Moving.active_feed ho.subset (ho.delay _).band (fun j => (hd j).legal) h ht (isOpen_analyticAt ℂ g)

end Hilbert16.Flags.Layout
