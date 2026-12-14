module

public import Hilbert16.Flags.Layout

@[expose] public section

/-!
# Promotion without losing old free coordinates

The promoted ordinary coordinate remains an auxiliary coordinate
subject to one graph equation. Only the residual of its negative
logarithm can start a new chain. Saturation leaves all old free
scales untouched.
-/

open Filter Asymptotics Set Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {l k : Filter α} {x d t : α → ℝ}

theorem Requires.sameHeight (hr : Requires l d x) (hd : Tendsto d l atTop)
    (hx : Tendsto x l atTop) : SameHeight l d x := by
  have hh := hr.2.trans_isLittleO (log_littleO hx)
  refine ⟨⟨1,?_⟩,hr.1⟩
  filter_upwards [eventually_lt hh hx,hd.eventually_gt_atTop 0] with a ha hp
  exact (Real.log_le_iff_le_exp hp).mp ha.le

theorem negative_log_grows (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ a in l, t a ≠ 0) :
    Tendsto (-log t) l atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hn⟩))

namespace Frame

variable {f g : Frame α}

theorem Valid.mono (hf : f.Valid l) (hk : k ≤ l) : f.Valid k := by
  refine ⟨⟨fun z hz => (hf.scales.grows z hz).mono_left hk,
    fun x hx y hy hne => (hf.scales.order x hx y hy hne).imp (·.mono hk) (·.mono hk)⟩,
    hf.dep,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨c,hc⟩ := hf.ordinary z hz
    exact ⟨c,hc.mono_left hk⟩
  refine Submodule.span_mono ?_ (hf.triangular z hz)
  rintro y ((⟨hy,hs⟩ | hy) | hy)
  · exact .inl (.inl ⟨hy,hs.mono hk⟩)
  · exact .inl (.inr hy)
  exact .inr hy

theorem Saturated.heightMono [k.NeBot] (hs : f.Saturated l) (hd : f.HeightOrder l) (hf : f.Valid l)
    (hk : k ≤ l) : f.Saturated k := by
  have he : ∀ x ∈ f.scales, ∀ y ∈ f.scales, Below k x y → Below l x y := by
    rintro x hx y hy ⟨n,hn⟩
    rcases hd x hx y hy n with h | h
    · exact h
    obtain ⟨a,ha,ha'⟩ := (hn.and (h.filter_mono hk)).exists
    exact (ha.not_gt ha').elim
  intro d hd x hx hh
  have hd' := hf.dep hd
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact (hs d hd x hx ⟨he _ hd' _ hx' hh.1,he _ hx' _ hd' hh.2⟩).mono hk

theorem Saturated.mono [k.NeBot] (hs : f.Saturated l) (hd : f.Decided l) (hf : f.Valid l)
    (hk : k ≤ l) : f.Saturated k :=
  hs.heightMono hd.heightOrder hf hk

theorem Saturated.protected [l.NeBot] (hs : f.Saturated l) (hf : f.Valid l)
    (hd : d ∈ f.dependent) (hx : x ∈ f.free) : ¬ Requires l d x := by
  intro hr
  have h := hf.scales.grows d (hf.dep hd)
  have he := hs d hd x hx (hr.sameHeight h (hf.grows_free hx))
  exact not_littleO_self (grows_log h) (hr.2.trans_isLittleO he)

theorem Valid.coords_card [l.NeBot] (hf : f.Valid l) :
    f.coords.card = f.free.card + f.ordinary.card := by
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz ho => ?_)
  obtain ⟨c,hc⟩ := hf.ordinary z ho
  exact not_tendsto_nhds_of_tendsto_atTop (hf.grows_free hz) c hc

/-- Data of an extension. The forward substitution
principle retains the actual logarithmic operations on the nodes. -/
structure Extends (f g : Frame α) (x : α → ℝ) : Prop where
  free : f.free ⊆ g.free
  ordinary : f.ordinary ⊆ g.ordinary
  dependent : f.dependent ⊆ g.dependent
  scales : f.scales ⊆ g.scales
  count : g.coords.card ≤ f.coords.card+1
  equation : x ∈ Submodule.span ℝ (↑g.nodes : Set (α → ℝ))
  forward : ∀ P : Submodule ℝ (α → ℝ), (∀ y ∈ f.nodes, y ∈ P) → x ∈ P →
    (∀ y ∈ g.dependent, y ∈ P → log y ∈ P) → ∀ y ∈ g.nodes, y ∈ P

theorem Extends.coords (h : f.Extends g x) : f.coords ⊆ g.coords :=
  Finset.union_subset_union h.free h.ordinary

theorem Valid.add_coordinate {u : Ultrafilter α} (hf : f.Valid u) (x : α → ℝ) :
    ∃ g, g.Valid u ∧ g.dependent = f.dependent ∧ f.Extends g x := by
  obtain ⟨r,c,hc,hr,_,hr'⟩ := insert_coordinate u hf.scales x
  have he : ∃ g : Frame α, g.dependent = f.dependent ∧ f.scales ⊆ g.scales ∧
      f.ordinary ⊆ g.ordinary ∧ g.nodes = insert r f.nodes ∧
      g.coords ⊆ insert r f.coords ∧ Separated u g.scales ∧
      ∀ z ∈ g.ordinary, ∃ a, Tendsto z u (𝓝 a) := by
    rcases hr' with ⟨_,hs⟩ | ho
    · refine ⟨⟨insert r f.scales,f.dependent,f.ordinary⟩,rfl,Finset.subset_insert ..,
        Finset.Subset.refl _,by simp [nodes],?_,hs,hf.ordinary⟩
      simp only [coords,free,Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert]
      grind
    refine ⟨⟨f.scales,f.dependent,insert r f.ordinary⟩,rfl,Finset.Subset.refl _,
      Finset.subset_insert ..,by simp [nodes],by simp [coords,free],hf.scales,?_⟩
    simpa only [Finset.forall_mem_insert] using And.intro ho hf.ordinary
  obtain ⟨g,hd,hs,ho,hn,hcn,hsep,hord⟩ := he
  have hv : g.Valid u := by
    refine ⟨hsep,hd ▸ hf.dep.trans hs,hord,fun y hy => ?_⟩
    refine Submodule.span_mono ?_ (hf.triangular y (hd ▸ hy))
    rintro z ((⟨hz,he⟩ | hz) | hz)
    · exact .inl (.inl ⟨hs hz,he⟩)
    · exact .inl (.inr (ho hz))
    exact .inr hz
  have hx : x-c • r ∈ Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) :=
    Submodule.span_mono (fun _ hz => Finset.mem_union_left _ hz.1) hr
  have hfree : f.free ⊆ g.free := by
    simp only [free,hd]
    exact Finset.sdiff_subset_sdiff_left _ hs
  refine ⟨g,hv,hd,hfree,ho,hd.symm.subset,hs,
    (Finset.card_le_card hcn).trans (Finset.card_insert_le ..),?_,?_⟩
  · rw [hn]
    let P := Submodule.span ℝ (↑(insert r f.nodes) : Set (α → ℝ))
    have h : x-c • r ∈ P := Submodule.span_mono (Finset.subset_insert ..) hx
    exact sub_add_cancel x (c • r) ▸ P.add_mem h (P.smul_mem c (Submodule.subset_span
      (Finset.mem_insert_self ..)))
  intro P hnodes hpx _
  have hp := P.sub_mem hpx (Submodule.span_le.mpr hnodes hx)
  have hr : r ∈ P := by rcases hc with rfl | rfl <;> simpa using hp
  rw [hn,Finset.forall_mem_insert]
  exact ⟨hr,hnodes⟩

theorem Saturated.extend {u : Ultrafilter α} (hs : f.Saturated u) (hf : f.Valid u) (x : α → ℝ) :
    ∃ g, g.Valid u ∧ g.Saturated u ∧ f.Extends g x := by
  obtain ⟨b,hb,hd,he⟩ := hf.add_coordinate x
  obtain ⟨g,hg,hs',hdep⟩ := hb.saturate
  have hfree : f.free ⊆ g.free := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨hg.scales (he.scales (Finset.mem_sdiff.mp hy).1),fun h => ?_⟩
    obtain ⟨d,hd',hh⟩ := hdep y h
    exact hs.protected hf (hd ▸ hd') hy hh
  have hc : g.coords.card ≤ b.coords.card := by
    rw [hg.valid.coords_card,hb.coords_card]
    exact hg.card_le
  exact ⟨g,hg.valid,hs',hfree,he.ordinary.trans hg.ordinary,he.dependent.trans hg.dependent,
    he.scales.trans hg.scales,hc.trans he.count,
    Submodule.span_mono (Finset.union_subset_union hg.scales hg.ordinary) he.equation,
    fun P hp hx he' => hg.forward_substitute P (he.forward P hp hx
      (fun y hy => he' y (hg.dependent hy))) he'⟩

/-- The extension exists on one subsequence with all countable
height comparisons decided. -/
theorem extend_heights (a : ℕ → α) (x : α → ℝ) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.HeightOrder (map a atTop)) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g x ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l := by
  let u := Ultrafilter.of (map a atTop)
  have hu : (u:Filter α) ≤ map a atTop := Ultrafilter.of_le _
  obtain ⟨g,hg,hs,he⟩ := (hs.heightMono hd hf hu).extend (hf.mono hu) x
  obtain ⟨σ,hm,hv,hs⟩ := (hg.records.and (hs.records hg)).extract hu
  exact ⟨σ,g,hm,he,hv,hs inferInstance⟩

theorem extend_sequence (a : ℕ → α) (x : α → ℝ) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.Decided (map a atTop)) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g x ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l :=
  extend_heights a x hf hs hd.heightOrder

structure EscapeEquation (g : Frame α) (l : Filter α) (x : α → ℝ) where
  coeff : (α → ℝ) → ℝ
  background : α → ℝ
  pivot : ↥g.scales
  positive : 0 < coeff pivot.val
  leading : ∀ y ∈ g.scales, coeff y ≠ 0 → y ≠ pivot.val → y =o[l] pivot.val
  affine : background ∈ Submodule.span ℝ (↑g.ordinary : Set (α → ℝ))
  converges : ∃ c, Tendsto background l (𝓝 c)
  identity : x = (∑ y ∈ g.scales, coeff y • y) + background
  remainder : (x - coeff pivot.val • pivot.val) =o[l] pivot.val

theorem Valid.escape [l.NeBot] (hg : g.Valid l) (hx : Tendsto x l atTop)
    (he : x ∈ Submodule.span ℝ (↑g.nodes : Set (α → ℝ))) :
    Nonempty (g.EscapeEquation l x) := by
  rw [nodes,Finset.coe_union,Submodule.span_union,Submodule.mem_sup] at he
  obtain ⟨s,hs,b,hb,he⟩ := he
  obtain ⟨c,_,hc⟩ := Submodule.mem_span_finset.mp hs
  rw [← hc] at he
  obtain ⟨e,hconv⟩ := tendsto_of_span hg.ordinary hb
  have hne : ∃ z ∈ g.scales, c z ≠ 0 := by
    by_contra! hn
    have hz : (∑ y ∈ g.scales, c y • y) = 0 :=
      Finset.sum_eq_zero (fun y hy => by rw [hn y hy,zero_smul])
    rw [hz,zero_add] at he
    exact not_tendsto_nhds_of_tendsto_atTop hx e (he ▸ hconv)
  obtain ⟨z,hz,hn,hl,hr⟩ := hg.scales.leading c b (isBigO_const_of_tendsto hconv one_ne_zero) hne
  rw [he] at hr
  exact ⟨⟨c,b,⟨z,hz⟩,positive_coefficient hx (hg.scales.grows z hz) hn hr,hl,hb,⟨e,hconv⟩,he.symm,hr⟩⟩

theorem EscapeEquation.graph (e : g.EscapeEquation l (-log t)) (a : α) (ha : t a ≠ 0) :
    |t a| = Real.exp (-(∑ y ∈ g.scales, e.coeff y * y a) - e.background a) := by
  have he := congrFun e.identity a
  simp only [Pi.neg_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  change -Real.log (t a) = _ at he
  rw [← Real.exp_log_eq_abs ha]
  congr 1
  linarith

/-- The scale and coordinate conclusions of Lemma 4.6.
The sign of the equation is recovered on either sign domain. -/
theorem promote_sequence (a : ℕ → α) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.Decided (map a atTop))
    (ht : Tendsto t (map a atTop) (𝓝 0)) (hn : ∀ᶠ x in map a atTop, t x ≠ 0) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g (-log t) ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l ∧ Nonempty (g.EscapeEquation l (-log t)) := by
  obtain ⟨σ,g,hm,he,hv,hs,hd⟩ := extend_sequence a (-log t) hf hs hd
  have hk : map (a ∘ σ) atTop ≤ map a atTop := by rw [← map_map]; exact map_mono hm.tendsto_atTop
  exact ⟨σ,g,hm,he,hv,hs,hd,hv.escape ((negative_log_grows ht hn).mono_left hk) he.equation⟩

end Frame
end Hilbert16.Flags
