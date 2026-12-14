module

public import Hilbert16.Flags.SideIncrement

@[expose] public section

/-! Uniform containment in the analytic domain on each moving
side of the zero branch. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {Y I : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
  (S : Set (I → ℂ))

def SideFeed : {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ K ⊆ J, IsCompact K → ∃ V ⊆ S, IsCompact V ∧
      ∀ᶠ w in L.sideFilter bg K (top h), Tree.feed (Tree.centers D) w ∈ V) ∧
    SideFeed (Tree.centers D) ((Nat.le_succ _).trans h)

variable {L bg J S} {D : I → Tree n Y q} {h : q ≤ n+1}

lemma side_feed_child {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} {K : Set Y} (hk : K ⊆ J) (hc : IsCompact K)
    (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.ConcentratesAll A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ w in L.sideFilter bg K (top h), Tree.feed (Tree.centers D) w ∈ V := by
  let a := Tree.tipFeed D
  have ha : ContinuousOn a K := (Tree.analytic_tipFeed D hl).continuousOn.mono hk
  obtain ⟨V,hV,hK,hv⟩ := exists_compact_between (hc.image_of_continuousOn ha) hs
    (image_subset_iff.mpr fun _ hy => ht (hk hy))
  refine ⟨V,hv,hV,?_⟩
  cases q with
  | zero =>
    filter_upwards [L.side_mem bg K (top h)] with w hw
    rw [Tree.feed_tip (Tree.centers D) (fun i => (hcD i).2)]
    exact interior_subset (hK (mem_image_of_mem _ hw))
  | succ q =>
    refine ⟨0,?_⟩
    filter_upwards [hd] with A hd β m _ B U p T ord W hi
    let j := top h
    have hj : j ≠ 0 := by intro e; have hv := congrArg Fin.val e; simp [j,top] at hv
    have hW := (hi.band.higher (Fin.zero_le j)).mem.filter_mono (T.flank_le j 0)
    refine eventually_compact hi.band.compact hW fun k hk' y hy ho => ?_
    have hp := hk'.trans ((T.flank_rim hj 0).trans (T.rim_annulus j 0))
    have he : Tendsto (fun x => Tree.feed (Tree.centers D) (T.point ord x)) k (𝓝 (Tree.tipFeed D y)) := by
      rw [Tree.center_feed]
      exact tendsto_pi_nhds.mpr fun i => (hd i T (hi.mono hk)).2.1 hp y hy ho
    exact he.eventually (mem_interior_iff_mem_nhds.mp (hK (mem_image_of_mem _ (hi.subset hy))))

theorem side_feed (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.ConcentratesAll A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : L.SideFeed bg J S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => side_feed_child hk hc hcD hl hd ht hs,
      ih (fun i => (hcD i).2) (fun i => (hl i).unroll.2 0) ?_ ht⟩
    filter_upwards [hd] with A hd i β m _ B U p T ord K hi
    exact (hd i T hi).2

end Hilbert16.Flags.Layout
