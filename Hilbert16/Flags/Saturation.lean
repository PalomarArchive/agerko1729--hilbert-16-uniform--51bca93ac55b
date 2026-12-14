module

public import Hilbert16.Flags.Height

@[expose] public section

/-!
# Finite saturation

We record the ambient coordinate functions as finite sets. Strict
little-o comparison orders the scales and gives the meaning of
"smaller" in a triangular relation. The relations are identities
of functions, including away from the anchors.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*}

/-- The collection of nodes and ordinary coordinates. -/
structure Frame (α : Type*) where
  scales : Finset (α → ℝ)
  dependent : Finset (α → ℝ)
  ordinary : Finset (α → ℝ)

namespace Frame

noncomputable def free (f : Frame α) : Finset (α → ℝ) := f.scales \ f.dependent

noncomputable def coords (f : Frame α) : Finset (α → ℝ) := f.free ∪ f.ordinary

noncomputable def nodes (f : Frame α) : Finset (α → ℝ) := f.scales ∪ f.ordinary

/-- Convergent ordinary coordinates give bounded backgrounds. The
constant function is allowed in the triangular affine relations. -/
def lower (f : Frame α) (l : Filter α) (x : α → ℝ) : Set (α → ℝ) :=
  {z | z ∈ f.scales ∧ z =o[l] x} ∪ ↑f.ordinary ∪ {1}

structure Valid (f : Frame α) (l : Filter α) : Prop where
  scales : Separated l f.scales
  dep : f.dependent ⊆ f.scales
  ordinary : ∀ z ∈ f.ordinary, ∃ a, Tendsto z l (𝓝 a)
  triangular : ∀ z ∈ f.dependent, log z ∈ Submodule.span ℝ (f.lower l z)

/-- In each height block every free logarithm is negligible relative
to every dependent logarithm. This also places the dependent scales
before the free scales in that block. -/
def Saturated (f : Frame α) (l : Filter α) : Prop :=
  ∀ d ∈ f.dependent, ∀ x ∈ f.free, SameHeight l d x → log x =o[l] log d

variable {f g k : Frame α} {l : Filter α} {x r : α → ℝ}

theorem Valid.grows_free (hf : f.Valid l) (hx : x ∈ f.free) : Tendsto x l atTop :=
  hf.scales.grows _ (Finset.mem_sdiff.mp hx).1

/-- A single conversion from free to dependent. The new residual
keeps its sign in the displayed linear identity. -/
structure Inserts (l : Filter α) (f g : Frame α) (x r : α → ℝ) : Prop where
  source : x ∈ f.free
  dependent : g.dependent = insert x f.dependent
  cases : (r ∉ f.scales ∧ g.scales = insert r f.scales ∧ g.ordinary = f.ordinary) ∨
    (g.scales = f.scales ∧ g.ordinary = insert r f.ordinary)
  small : r =O[l] log x
  change : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
    log x - c • r ∈ Submodule.span ℝ {z ∈ f.scales | z =o[l] x}

theorem Inserts.scales (h : Inserts l f g x r) : f.scales ⊆ g.scales := by
  rcases h.cases with ⟨_, he, _⟩ | ⟨he, _⟩ <;> simp [he]

theorem Inserts.ordinary (h : Inserts l f g x r) : f.ordinary ⊆ g.ordinary := by
  rcases h.cases with ⟨_, _, he⟩ | ⟨_, he⟩ <;> simp [he]

theorem Inserts.free (h : Inserts l f g x r) : g.free ⊆ insert r (f.free.erase x) := by
  rcases h.cases with ⟨_, he, _⟩ | ⟨he, _⟩ <;>
    simp only [Frame.free, Finset.subset_iff, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_sdiff, h.dependent, he] <;> grind

theorem Inserts.valid (h : Inserts l f g x r) (hf : f.Valid l)
    (hs : Separated l g.scales) (ho : ∀ z ∈ g.ordinary, ∃ a, Tendsto z l (𝓝 a)) :
    g.Valid l := by
  have hx := (Finset.mem_sdiff.mp h.source).1
  refine ⟨hs, ?_, ho, ?_⟩
  · rw [h.dependent]
    exact Finset.insert_subset (h.scales hx) (hf.dep.trans h.scales)
  intro z hz
  rw [h.dependent, Finset.mem_insert] at hz
  rcases hz with he | hz
  · subst z
    obtain ⟨c, _, hc⟩ := h.change
    let P := Submodule.span ℝ (g.lower l x)
    have hm : log x - c • r ∈ P := by
      refine Submodule.span_mono ?_ hc
      exact fun _ hv => Or.inl (Or.inl ⟨h.scales hv.1, hv.2⟩)
    have hr : r ∈ g.lower l x := by
      rcases h.cases with ⟨_, hs, _⟩ | ⟨_, ho⟩
      · exact .inl (.inl ⟨by simp [hs], h.small.trans_isLittleO (log_littleO (hf.grows_free h.source))⟩)
      · exact .inl (.inr (by simp [ho]))
    simpa only [sub_add_cancel] using P.add_mem hm (P.smul_mem c (Submodule.subset_span hr))
  · refine Submodule.span_mono ?_ (hf.triangular z hz)
    exact union_subset_union (union_subset_union
      (fun _ hv => ⟨h.scales hv.1, hv.2⟩) h.ordinary) Subset.rfl

/-- Lemma 4.4. The other nodes keep their values and all contributions
to the shift are of smaller order than the logged node. -/
theorem Valid.insert_log {u : Ultrafilter α} (hf : f.Valid u) (hx : x ∈ f.free) :
    ∃ (g : Frame α) (r : α → ℝ), g.Valid u ∧ Inserts u f g x r := by
  obtain ⟨r, c, hc, he, hr, hor⟩ := insert_coordinate u hf.scales (log x)
  have he' : log x - c • r ∈ Submodule.span ℝ {z ∈ f.scales | z =o[(u : Filter α)] x} := by
    refine Submodule.span_mono ?_ he
    exact fun _ hz => ⟨hz.1, hz.2.trans_isLittleO (log_littleO (hf.grows_free hx))⟩
  rcases hor with ⟨hn, hs⟩ | ho
  · let g : Frame α := ⟨insert r f.scales, insert x f.dependent, f.ordinary⟩
    have hi : Inserts u f g x r := ⟨hx, rfl, .inl ⟨hn, rfl, rfl⟩, hr, c, hc, he'⟩
    exact ⟨g, r, hi.valid hf hs hf.ordinary, hi⟩
  · let g : Frame α := ⟨f.scales, insert x f.dependent, insert r f.ordinary⟩
    have hi : Inserts u f g x r := ⟨hx, rfl, .inr ⟨rfl, rfl⟩, hr, c, hc, he'⟩
    refine ⟨g, r, hi.valid hf hf.scales ?_, hi⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ho
    · exact hf.ordinary z hz

/-- A finite sequence of logarithmic changes, retaining validity at
every intermediate frame. -/
inductive Reaches (l : Filter α) : Frame α → Frame α → Prop
  | refl {f : Frame α} (hf : f.Valid l) : Reaches l f f
  | step {f g k : Frame α} {x r : α → ℝ} (h : Reaches l f g) (hi : Inserts l g k x r) (hk : k.Valid l) :
      Reaches l f k

theorem Reaches.valid (h : Reaches l f g) : g.Valid l := by cases h <;> assumption

theorem Reaches.trans (h : Reaches l f g) (h' : Reaches l g k) : Reaches l f k := by
  induction h' with
  | refl _ => exact h
  | step _ hi hk ih => exact ih.step hi hk

theorem Reaches.scales (h : Reaches l f g) : f.scales ⊆ g.scales := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => exact ih.trans hi.scales

theorem Reaches.dependent (h : Reaches l f g) : f.dependent ⊆ g.dependent := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => rw [hi.dependent]; exact ih.trans (Finset.subset_insert ..)

theorem Reaches.ordinary (h : Reaches l f g) : f.ordinary ⊆ g.ordinary := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => exact ih.trans hi.ordinary

theorem Valid.convert_all {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ f.scales ⊆ g.dependent := by
  suffices aux : ∀ S : Finset (α → ℝ), S ⊆ f.scales →
      ∃ g, Reaches u f g ∧ S ⊆ g.dependent from aux _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨f, .refl hf, Finset.empty_subset _⟩
  | @insert x S _ ih =>
    intro hs
    obtain ⟨g, hg, hS⟩ := ih ((Finset.subset_insert x S).trans hs)
    by_cases hx : x ∈ g.dependent
    · exact ⟨g, hg, Finset.insert_subset hx hS⟩
    have hx' : x ∈ g.free := Finset.mem_sdiff.mpr ⟨hg.scales (hs (Finset.mem_insert_self ..)), hx⟩
    obtain ⟨k, r, hk, hi⟩ := hg.valid.insert_log hx'
    exact ⟨k, hg.step hi hk, hi.dependent ▸ Finset.insert_subset_insert x hS⟩

private def Needed (l : Filter α) (D : Finset (α → ℝ)) (x : α → ℝ) : Prop :=
  ∃ d ∈ D, Requires l d x

/-- Follow the single new residual until it no longer needs to be
converted. No new free node requiring a conversion remains. -/
private theorem convert_chain (u : Ultrafilter α) (D : Finset (α → ℝ)) (x : α → ℝ)
    (hf : f.Valid u) (hd : ∀ d ∈ f.dependent, Needed u D d)
    (hx : x ∈ f.free) (hn : Needed u D x) :
    ∃ g, Reaches u f g ∧ (∀ d ∈ g.dependent, Needed u D d) ∧
      ∀ z ∈ g.free, Needed u D z → z ∈ f.free.erase x := by
  induction x using (wellFounded_descendant (l := (u : Filter α)) D).induction generalizing f with
  | h x ih =>
    obtain ⟨g, r, hg, hi⟩ := hf.insert_log hx
    have hr : Reaches u f g := (Reaches.refl hf).step hi hg
    have hD : ∀ d ∈ g.dependent, Needed u D d := by
      rw [hi.dependent, Finset.forall_mem_insert]
      exact ⟨hn, hd⟩
    by_cases he : r ∈ g.free ∧ Needed u D r
    · obtain ⟨k, hk, hdk, hk'⟩ := ih r ⟨hf.grows_free hx, hi.small, hn⟩ hg hD he.1 he.2
      refine ⟨k, hr.trans hk, hdk, fun z hz hz' => ?_⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hk' z hz hz')
      exact (Finset.mem_insert.mp (hi.free hmem)).resolve_left hne
    · refine ⟨g, hr, hD, fun z hz hz' => ?_⟩
      exact (Finset.mem_insert.mp (hi.free hz)).resolve_left (fun h => he (h ▸ ⟨hz, hz'⟩))

/-- Saturate without converting any free scale already separated
from all original dependent nodes. -/
theorem Valid.saturate {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ g.Saturated u ∧
      ∀ x ∈ g.dependent, ∃ d ∈ f.dependent, Requires u d x := by
  let D := f.dependent
  have aux : ∀ S : Finset (α → ℝ), ∀ k : Frame α, k.Valid u →
      (∀ d ∈ k.dependent, Needed u D d) → (∀ x ∈ k.free, Needed u D x → x ∈ S) →
      ∃ g, Reaches u k g ∧ g.Saturated u ∧ ∀ d ∈ g.dependent, Needed u D d := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro k hk hdep hfree
      by_cases h : k.Saturated u
      · exact ⟨k, .refl hk, h, hdep⟩
      unfold Saturated at h
      push Not at h
      obtain ⟨d, hd, x, hx, hh, hlog⟩ := h
      obtain ⟨e, he, hed⟩ := hdep d hd
      have hn : Needed u D x := ⟨e, he, hed.trans ⟨hh.2, bigO_of_not_littleO hlog⟩⟩
      obtain ⟨p, hp, hdp, hfp⟩ := convert_chain u D x hk hdep hx hn
      have hs : ∀ y ∈ p.free, Needed u D y → y ∈ S.erase x := by
        intro y hy hy'
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hfp y hy hy')
        exact Finset.mem_erase.mpr ⟨hne, hfree y hmem hy'⟩
      obtain ⟨g, hg, hs, hdg⟩ := ih (S.erase x) (Finset.erase_ssubset (hfree _ hx hn))
        p hp.valid hdp hs
      exact ⟨g, hp.trans hg, hs, hdg⟩
  exact aux f.free f hf (fun d hd => ⟨d, hd, Requires.refl _ _⟩) (fun _ h _ => h)

/-- Proposition 4.5. Finitely many logarithmic changes suffice and
all initially present scales can be made dependent. -/
theorem Valid.finite_saturation {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ g.Saturated u ∧ f.scales ⊆ g.dependent := by
  obtain ⟨p, hp, hd⟩ := hf.convert_all
  obtain ⟨g, hg, hs, _⟩ := hp.valid.saturate
  exact ⟨g, hp.trans hg, hs, hd.trans hg.dependent⟩

end Frame
end Hilbert16.Flags
