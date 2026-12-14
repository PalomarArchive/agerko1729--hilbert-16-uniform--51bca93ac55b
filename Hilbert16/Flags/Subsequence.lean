module

public import Hilbert16.Flags.Saturation
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

/-!
# Returning from the ultrafilter to a subsequence

All decisions made in a finite sequence of insertions together with
comparisons of every finite exponential height require only countably
many eventual inequalities. They can therefore be enforced on one
strictly increasing subsequence of the original anchors.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α ι : Type*} {l : Filter α} {x y : α → ℝ}

/-- A countably generated weakening of the filter suffices to record
the property `P`. -/
def Records (l : Filter α) (P : Filter α → Prop) : Prop :=
  ∃ h : Filter α, h.IsCountablyGenerated ∧ l ≤ h ∧ ∀ k ≤ h, P k

namespace Records

variable {P Q : Filter α → Prop}

theorem of_forall (h : ∀ k, P k) : Records l P :=
  ⟨⊤, inferInstance, le_top, fun k _ => h k⟩

theorem mono (h : Records l P) (hp : ∀ k, P k → Q k) : Records l Q := by
  obtain ⟨f, hf, hle, hP⟩ := h
  exact ⟨f, hf, hle, fun k hk => hp k (hP k hk)⟩

theorem and (hP : Records l P) (hQ : Records l Q) : Records l (fun k => P k ∧ Q k) := by
  obtain ⟨f, hf, hl, hp⟩ := hP
  obtain ⟨g, hg, hl', hq⟩ := hQ
  exact ⟨f ⊓ g, inferInstance, le_inf hl hl',
    fun k hk => ⟨hp k (hk.trans inf_le_left), hq k (hk.trans inf_le_right)⟩⟩

theorem all [Countable ι] {P : ι → Filter α → Prop} (h : ∀ i, Records l (P i)) :
    Records l (fun k => ∀ i, P i k) := by
  choose f hf hl hp using h
  exact ⟨⨅ i, f i, inferInstance, le_iInf hl, fun k hk i => hp i k (hk.trans (iInf_le f i))⟩

theorem finite {S : Finset ι} {P : ι → Filter α → Prop} (h : ∀ i ∈ S, Records l (P i)) :
    Records l (fun k => ∀ i ∈ S, P i k) :=
  (all (fun i : S => h i i.2)).mono (fun _ h i hi => h ⟨i, hi⟩)

theorem eventually {p : α → Prop} (h : ∀ᶠ a in l, p a) :
    Records l (fun k => ∀ᶠ a in k, p a) :=
  ⟨𝓟 {a | p a}, inferInstance, le_principal_iff.mpr h, fun _ hk => le_principal_iff.mp hk⟩

theorem tendsto {β : Type*} {f : α → β} {t : Filter β} [t.IsCountablyGenerated]
    (h : Tendsto f l t) : Records l (fun k => Tendsto f k t) :=
  ⟨comap f t, inferInstance, map_le_iff_le_comap.mp h, fun _ hk => map_le_iff_le_comap.mpr hk⟩

theorem bigO (h : x =O[l] y) : Records l (fun k => x =O[k] y) := by
  obtain ⟨c, hc⟩ := h.bound
  exact (eventually hc).mono (fun _ h => IsBigO.of_bound c h)

theorem littleO (h : x =o[l] y) : Records l (fun k => x =o[k] y) := by
  have hz : ∀ᶠ a in l, y a = 0 → x a = 0 := by
    filter_upwards [h.bound one_pos] with a ha he
    simpa [he] using ha
  exact ((eventually hz).and (tendsto h.tendsto_div_nhds_zero)).mono
    (fun _ hk => isLittleO_of_tendsto' hk.1 hk.2)

theorem littleO_imp : Records l (fun k => x =o[l] y → x =o[k] y) := by
  by_cases h : x =o[l] y
  · exact (littleO h).mono (fun _ hk _ => hk)
  · exact of_forall fun _ hx => (h hx).elim

theorem extract [l.NeBot] {a : ℕ → α} (ha : l ≤ map a atTop) (hr : Records l P) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ P (map (a ∘ σ) atTop) := by
  obtain ⟨h, hc, hle, hp⟩ := hr
  obtain ⟨σ, hm, hs⟩ := subseq_tendsto_of_neBot (NeBot.mono inferInstance (le_inf hle ha))
  exact ⟨σ, hm, hp _ hs⟩

end Records

namespace Frame

variable {f g : Frame α}

theorem Valid.records (hf : f.Valid l) : Records l (fun k => f.Valid k) := by
  have hS := Records.finite (fun z hz => Records.tendsto (hf.scales.grows z hz))
  have hO : Records l (fun k => ∀ z ∈ f.ordinary, ∃ a, Tendsto z k (𝓝 a)) := by
    refine Records.finite fun z hz => ?_
    obtain ⟨a, ha⟩ := hf.ordinary z hz
    exact (Records.tendsto ha).mono (fun _ hk => ⟨a, hk⟩)
  have hR : Records l (fun k => ∀ x ∈ f.scales, ∀ y ∈ f.scales, x =o[l] y → x =o[k] y) :=
    Records.finite fun _ _ => Records.finite fun _ _ => Records.littleO_imp
  refine (hS.and (hO.and hR)).mono ?_
  rintro k ⟨hs, ho, hr⟩
  refine ⟨⟨hs, fun x hx y hy h => (hf.scales.order x hx y hy h).imp
    (hr x hx y hy) (hr y hy x hx)⟩, hf.dep, ho, ?_⟩
  intro z hz
  refine Submodule.span_mono ?_ (hf.triangular z hz)
  exact union_subset_union (union_subset_union (fun y hy => ⟨hy.1, hr y hy.1 z (hf.dep hz) hy.2⟩)
    Subset.rfl) Subset.rfl

theorem Inserts.records (h : Inserts l f g x y) : Records l (fun k => Inserts k f g x y) := by
  have hR : Records l (fun k => ∀ z ∈ f.scales, z =o[l] x → z =o[k] x) :=
    Records.finite fun _ _ => Records.littleO_imp
  refine ((Records.bigO h.small).and hR).mono ?_
  rintro k ⟨hs, hr⟩
  obtain ⟨c, hc, he⟩ := h.change
  refine ⟨h.source, h.dependent, h.cases, hs, c, hc, Submodule.span_mono ?_ he⟩
  exact fun z hz => ⟨hz.1, hr z hz.1 hz.2⟩

theorem Reaches.records (h : Reaches l f g) : Records l (fun k => Reaches k f g) := by
  induction h with
  | refl hf => exact hf.records.mono fun _ hk => .refl hk
  | step _ hi hg ih =>
    exact (ih.and (hi.records.and hg.records)).mono fun _ hk => hk.1.step hk.2.1 hk.2.2

/-- The diagonal comparison at every height in Definition 4.2. -/
def Decided (f : Frame α) (l : Filter α) : Prop :=
  ∀ x ∈ f.scales, ∀ y ∈ f.scales, ∀ h : ℕ, (∀ᶠ a in l, x a ≤ Real.exp^[h] (y a)) ∨
    (∀ᶠ a in l, Real.exp^[h] (y a) < x a)

theorem Saturated.records {u : Ultrafilter α} (hs : f.Saturated u) (hf : f.Valid u) :
    Records u (fun k => k.NeBot → f.Saturated k ∧ f.Decided k) := by
  have hD : Records u (fun k => ∀ x ∈ f.scales, ∀ y ∈ f.scales, ∀ h : ℕ,
      ((∀ᶠ a in (u : Filter α), x a ≤ Real.exp^[h] (y a)) ∧
       (∀ᶠ a in k, x a ≤ Real.exp^[h] (y a))) ∨ (∀ᶠ a in k, Real.exp^[h] (y a) < x a)) := by
    refine Records.finite fun x _ => Records.finite fun y _ => Records.all fun h => ?_
    by_cases he : ∀ᶠ a in (u : Filter α), x a ≤ Real.exp^[h] (y a)
    · exact (Records.eventually he).mono fun _ hk => .inl ⟨he, hk⟩
    · push Not at he
      exact (Records.eventually he).mono fun _ hk => .inr hk
  have hL : Records u (fun k => ∀ d ∈ f.dependent, ∀ x ∈ f.free,
      log x =o[(u : Filter α)] log d → log x =o[k] log d) :=
    Records.finite fun _ _ => Records.finite fun _ _ => Records.littleO_imp
  refine (hD.and hL).mono ?_
  rintro k ⟨hd, hl⟩ hne
  have hb : ∀ x ∈ f.scales, ∀ y ∈ f.scales, Below k x y → Below u x y := by
    rintro x hx y hy ⟨h, hh⟩
    rcases hd x hx y hy h with he | he
    · exact ⟨h, he.1⟩
    · obtain ⟨a, ha, ha'⟩ := (hh.and he).exists
      exact (ha.not_gt ha').elim
  refine ⟨?_, fun x hx y hy h => (hd x hx y hy h).imp_left And.right⟩
  intro d hd' x hx he
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact hl _ hd' _ hx (hs d hd' x hx
    ⟨hb d (hf.dep hd') x hx' he.1, hb x hx' d (hf.dep hd') he.2⟩)

end Frame

/-- Lemma 4.1 and Proposition 4.5 along a subsequence of the
original anchors. Extra countably many conditions (for instance,
escape of a specific clock to infinity) may be retained. -/
theorem exists_initial_frame (a : ℕ → α) (X : Finset (α → ℝ))
    (u : Ultrafilter α) (hu : (u : Filter α) ≤ map a atTop)
    {P : Filter α → Prop} (hP : Records u P) :
    ∃ (σ : ℕ → ℕ) (f g : Frame α), StrictMono σ ∧
      let k := map (a ∘ σ) atTop
      P k ∧ f.dependent = ∅ ∧ f.scales.card + f.ordinary.card ≤ X.card ∧
      Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) = Submodule.span ℝ ↑X ∧
      f.Valid k ∧ Frame.Reaches k f g ∧ f.scales ⊆ g.dependent ∧ g.Saturated k ∧ g.Decided k := by
  obtain ⟨S, R, hS, hR, hc, he⟩ := linear_reduction u X
  let f : Frame α := ⟨S, ∅, R⟩
  have hf : f.Valid u := ⟨hS, Finset.empty_subset _, hR, by simp [f]⟩
  obtain ⟨g, hg, hs, hd⟩ := hf.finite_saturation
  have h := hP.and (hf.records.and (hg.records.and (hs.records hg.valid)))
  obtain ⟨σ, hσ, hpk, hfk, hgk, hs⟩ := h.extract hu
  exact ⟨σ, f, g, hσ, hpk, rfl, hc, he, hfk, hgk, hd, hs inferInstance⟩

end Hilbert16.Flags
