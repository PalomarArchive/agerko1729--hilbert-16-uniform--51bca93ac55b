module

public import Hilbert16.Flags.ActiveLimit

@[expose] public section

/-! Analytic domains for finite tuples of trimmed inputs on
the active bands and their sides. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {β Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : I → Tree n Y q} {h : q ≤ n+1}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] {S V : Set (I → ℂ)} {J K : Set Y}

namespace Moving
def ActiveFeed (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) (S : Set (I → ℂ)) :
    {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∃ V ⊆ S, IsCompact V ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points 0 (T.active (top h) δ),
      Tree.feed D (T.point ord x) ∈ V) ∧ ActiveFeed T ord S (Tree.centers D) ((Nat.le_succ _).trans h)

omit [Fintype I] in
lemma center_tendsto {W : Tree n Y q} (hl : W.Legal J) {u : Filter (β × ℂ)} {y : Y}
    (hy : y ∈ J) (ho : Tendsto ord u (𝓝 y)) (hr : Tendsto (T.eval ord W.root - W.centerValue ∘ ord) u (𝓝 0)) :
    Tendsto (T.eval ord W.root) u (𝓝 (W.centerValue y)) := by
  have ha : ContinuousAt W.centerValue y := by rw [Tree.center_array]; exact (hl.analytic_array _ _ hy).continuousAt
  simpa only [zero_add,Pi.sub_apply,sub_add_cancel] using hr.add (ha.tendsto.comp ho)

variable [m.NeBot]
lemma active_image {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ i, (D i).Legal J) (hc : ∀ i, T.ActiveLimit ord k (D i) h) (ht : Tree.tipFeed D '' K ⊆ interior V) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points k (T.active (top h) δ), Tree.feed D (T.point ord x) ∈ V := by
  filter_upwards [eventually_all.mpr (fun i => (hc i).1)] with δ hr
  have hm := ((ho.higher (Fin.zero_le (top h))).mem.filter_mono ((T.active_zone _ δ k).trans (T.later (Nat.zero_le k))))
  refine eventually_compact ho.compact hm fun u hu y hy ht' => ?_
  have he : Tendsto (fun x => Tree.feed D (T.point ord x)) u (𝓝 (Tree.tipFeed D y)) := by
    rw [Tree.center_feed]
    exact tendsto_pi_nhds.mpr fun i => center_tendsto (hl i) (hk hy) ht' ((hr i).mono_left hu)
  exact he.eventually (mem_interior_iff_mem_nhds.mp (ht (mem_image_of_mem _ hy)))

theorem active_feed (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hl : ∀ i, (D i).Legal J)
    (hc : ∀ i, T.ActiveLimit ord 0 (D i) h) (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    T.ActiveFeed ord S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih (fun i => (hl i).unroll.2 0) (fun i => (hc i).2) ht⟩
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between
      (ho.compact.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk)) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    exact ⟨V,hv,hV,active_image hk ho hl hc hK⟩

lemma ActiveFeed.child {h : q+1 ≤ n+1} (hc : T.ActiveFeed ord S D ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (ht : MapsTo (Tree.tipFeed D) J S) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ x in T.narrow (top h) 0, Tree.feed D (T.point ord x) ∈ V := by
  cases q with
  | zero =>
    let g := Tree.tipFeed D
    refine ⟨g '' K,image_subset_iff.mpr (fun _ hy => ht (hk hy)),
      ho.compact.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk),?_⟩
    filter_upwards [ho.mem.filter_mono (T.narrow_zone _ _)] with x hx
    rw [Tree.feed_tip D hcD]
    exact mem_image_of_mem _ hx
  | succ q =>
    obtain ⟨V,hv,hc,he⟩ := hc.1
    obtain ⟨δ,hd,hu⟩ := (tiny.and he).exists
    exact ⟨V,hv,hc,hu.filter_mono (T.narrow_child (top h) 0 hd)⟩

end Moving

variable {bg : Fin (n+1) → Y → ℂ}

theorem active_side_feed (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.LimitAll k A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : L.SideFeed bg J S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => ?_,ih (fun i => (hcD i).2) (fun i => (hl i).unroll.2 0) ?_ ht⟩
    swap
    · filter_upwards [hd] with A ha i β m _ B U p T ord W hi
      exact (ha i T hi).2
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between
      (hc.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk)) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    refine ⟨V,hv,hV,?_⟩
    cases q with
    | zero =>
      filter_upwards [L.side_mem bg K (top h)] with w hw
      rw [Tree.feed_tip (Tree.centers D) (fun i => (hcD i).2)]
      exact interior_subset (hK (mem_image_of_mem _ hw))
    | succ q =>
      refine ⟨k,?_⟩
      filter_upwards [hd] with A ha β m _ B U p T ord W hi
      have hu := Moving.active_image (D := Tree.centers D) (hi.subset.trans hk) hi.band
        (fun i => (hl i).unroll.2 0) (fun i => (ha i T (hi.mono hk)).2) ((image_mono hi.subset).trans hK)
      obtain ⟨δ,he,hh⟩ := (Moving.tiny.and hu).exists
      exact hh.filter_mono (T.flank_child_active (top h) k he)

end Hilbert16.Flags.Layout
