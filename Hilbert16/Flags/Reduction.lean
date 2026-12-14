module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Elimination along the anchors

Here a scale is a real-valued function tending to positive infinity. We
work over one ultrafilter to make successive comparisons without changing
earlier choices. The functions themselves retain their whole domain,
including directions in which the anchors do not move.
-/

open Filter Asymptotics Set
open scoped Topology

namespace Hilbert16.Flags

variable {α : Type*}

/-- Real values have a limit in the extended line along any ultrafilter. -/
theorem trichotomy (u : Ultrafilter α) (x : α → ℝ) :
    Tendsto x u atTop ∨ Tendsto x u atBot ∨ ∃ c, Tendsto x u (𝓝 c) := by
  by_cases h : Tendsto x u atTop
  · exact Or.inl h
  by_cases h' : Tendsto x u atBot
  · exact Or.inr (Or.inl h')
  right
  right
  rw [tendsto_atTop] at h
  rw [tendsto_atBot] at h'
  push Not at h h'
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := h'
  have hab : Icc a b ∈ u.map x := by
    change ∀ᶠ k in (u : Filter α), a ≤ x k ∧ x k ≤ b
    filter_upwards [ha, hb] with k hk hk'
    exact ⟨hk.le, hk'.le⟩
  obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map x) hab
  exact ⟨c, hc⟩

theorem bigO_of_not_littleO {u : Ultrafilter α} {x y : α → ℝ}
    (h : ¬ x =o[(u : Filter α)] y) : y =O[(u : Filter α)] x := by
  rw [isLittleO_iff] at h
  push Not at h
  obtain ⟨c, hc, he⟩ := h
  refine IsBigO.of_bound c⁻¹ (he.mono fun k hk => ?_)
  exact (le_inv_mul_iff₀ hc).mpr hk.le

/-- Cancellation of the limiting ratio lowers the order at a pivot. -/
theorem cancel_pivot {u : Ultrafilter α} {x y : α → ℝ} (hy : Tendsto y u atTop)
    (h : ¬ y =o[(u : Filter α)] x) :
    ∃ c : ℝ, (x - c • y) =o[(u : Filter α)] y := by
  rcases trichotomy u (fun k => x k / y k) with hp | hn | ⟨c, hc⟩
  · exact (h (IsLittleO.of_tendsto_div_atTop hp)).elim
  · exact (h (IsLittleO.of_tendsto_div_atBot hn)).elim
  have hy' : ∀ᶠ k in (u : Filter α), y k ≠ 0 := (hy.eventually_gt_atTop 0).mono fun _ hk => hk.ne'
  refine ⟨c, isLittleO_of_tendsto' (hy'.mono fun _ hk he => (hk he).elim) ?_⟩
  have hs : Tendsto (fun k => x k / y k - c) u (𝓝 0) := by simpa using hc.sub_const c
  refine hs.congr' (hy'.mono fun k hk => ?_)
  simp [sub_div, hk]

/-- Gaussian elimination against any finite family of scales. Only scales
of at most the order of the input are subtracted. The residual is either
negligible relative to, or dominates, each old scale. -/
theorem eliminate (u : Ultrafilter α) (S : Finset (α → ℝ))
    (hS : ∀ z ∈ S, Tendsto z u atTop) (x : α → ℝ) :
    ∃ r : α → ℝ, x - r ∈ Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x} ∧
      r =O[(u : Filter α)] x ∧ ∀ z ∈ S, r =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] r := by
  classical
  induction S using Finset.strongInduction generalizing x with
  | H S ih =>
    by_cases h : ∀ z ∈ S, x =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] x
    · exact ⟨x, by simp, isBigO_refl x _, h⟩
    push Not at h
    obtain ⟨y, hy, hxy, hyx⟩ := h
    have hb := bigO_of_not_littleO hxy
    obtain ⟨c, hc⟩ := cancel_pivot (hS y hy) hyx
    let w := x - c • y
    have hw : w =O[(u : Filter α)] x := hc.isBigO.trans hb
    obtain ⟨r, hr, hrw, hrS⟩ := ih (S.erase y) (Finset.erase_ssubset hy)
      (fun z hz => hS z (Finset.mem_of_mem_erase hz)) w
    let P := Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x}
    have he : w - r ∈ P := by
      refine Submodule.span_mono ?_ hr
      exact fun z hz => ⟨Finset.mem_of_mem_erase hz.1, hz.2.trans hw⟩
    have hcy : c • y ∈ P := P.smul_mem c (Submodule.subset_span ⟨hy, hb⟩)
    refine ⟨r, ?_, hrw.trans hw, fun z hz => ?_⟩
    · rw [show x - r = c • y + (w - r) by dsimp [w]; abel]
      exact P.add_mem hcy he
    · by_cases hzy : z = y
      · subst z
        exact .inl (hrw.trans_isLittleO hc)
      · exact hrS z (Finset.mem_erase.mpr ⟨hzy, hz⟩)

open scoped Classical

/-- All scales diverge, and any two scales are strictly separated. -/
structure Separated (l : Filter α) (S : Finset (α → ℝ)) : Prop where
  grows : ∀ z ∈ S, Tendsto z l atTop
  order : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x =o[l] y ∨ y =o[l] x

theorem Separated.insert {l : Filter α} {S : Finset (α → ℝ)} (h : Separated l S)
    {r : α → ℝ} (hr : Tendsto r l atTop) (hs : ∀ z ∈ S, r =o[l] z ∨ z =o[l] r) :
    Separated l (insert r S) := by
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hr
    · exact h.grows _ hz
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with he | hx' <;>
      rcases Finset.mem_insert.mp hy with he' | hy'
    · exact (hne (he.trans he'.symm)).elim
    · rw [he]; exact hs _ hy'
    · rw [he']; exact (hs _ hx').symm
    · exact h.order x hx' y hy' hne

/-- Either introduce a new scale or keep the convergent residual.
The sign is explicit, so the change of coordinate is invertible even
if the residual happens to vanish on the anchors. -/
theorem insert_coordinate (u : Ultrafilter α) {S : Finset (α → ℝ)}
    (hS : Separated u S) (x : α → ℝ) :
    ∃ (r : α → ℝ) (c : ℝ), (c = 1 ∨ c = -1) ∧
      x - c • r ∈ Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x} ∧
      r =O[(u : Filter α)] x ∧
      ((r ∉ S ∧ Separated u (insert r S)) ∨ ∃ a, Tendsto r u (𝓝 a)) := by
  obtain ⟨r, hr, hb, hs⟩ := eliminate u S hS.grows x
  have extend : ∀ v : α → ℝ, Tendsto v u atTop →
      (∀ z ∈ S, v =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] v) →
      v ∉ S ∧ Separated u (insert v S) := by
    intro v hv h
    refine ⟨fun hm => ?_, hS.insert hv h⟩
    have h' := (h v hm).elim id id
    obtain ⟨k, hk, hk'⟩ := ((hv.eventually_gt_atTop 0).and (h'.bound (by norm_num : (0 : ℝ) < 1/2))).exists
    rw [Real.norm_eq_abs, abs_of_pos hk] at hk'
    linarith
  rcases trichotomy u r with hp | hn | hc
  · exact ⟨r, 1, .inl rfl, by simpa using hr, hb, .inl (extend _ hp hs)⟩
  · exact ⟨-r, -1, .inr rfl, by simpa using hr, hb.neg_left,
      .inl (extend _ (tendsto_neg_atBot_atTop.comp hn)
        (fun z hz => (hs z hz).imp IsLittleO.neg_left IsLittleO.neg_right))⟩
  · exact ⟨r, 1, .inl rfl, by simpa using hr, hb, .inr hc⟩

/-- Linear reduction in the span of the original coordinates. If the
original family is a basis, the cardinality bound and span equality
force the new family to be a basis too. -/
theorem linear_reduction (u : Ultrafilter α) (X : Finset (α → ℝ)) :
    ∃ S R : Finset (α → ℝ), Separated u S ∧ (∀ r ∈ R, ∃ a, Tendsto r u (𝓝 a)) ∧
      S.card + R.card ≤ X.card ∧
      Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) = Submodule.span ℝ ↑X := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨S, R, hS, hR, hcard, heq⟩ := ih
    obtain ⟨r, c, hc, hr, _, hor⟩ := insert_coordinate u hS x
    have hcr : x - c • r ∈ Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) :=
      Submodule.span_mono (fun z hz => Finset.mem_union_left R hz.1) hr
    let P := Submodule.span ℝ (↑(insert r (S ∪ R)) : Set (α → ℝ))
    let Q := Submodule.span ℝ (↑(insert x X) : Set (α → ℝ))
    have hp : Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) ≤ P :=
      Submodule.span_mono (Finset.subset_insert _ _)
    have hq : Submodule.span ℝ (↑X : Set (α → ℝ)) ≤ Q :=
      Submodule.span_mono (Finset.subset_insert _ _)
    have hxr : P = Q := by
      have hpx : x ∈ P := by
        have hm := P.add_mem (hp hcr) (P.smul_mem c (Submodule.subset_span (Finset.mem_insert_self ..)))
        simpa using hm
      have hqr : r ∈ Q := by
        rw [heq] at hcr
        have hm := Q.sub_mem (Submodule.subset_span (Finset.mem_insert_self ..)) (hq hcr)
        rcases hc with rfl | rfl <;> simpa using hm
      apply le_antisymm
      · refine Submodule.span_le.mpr (fun z hz => ?_)
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hqr
        · exact hq (heq ▸ Submodule.subset_span hz)
      · refine Submodule.span_le.mpr (fun z hz => ?_)
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hpx
        · exact hp (heq.symm ▸ Submodule.subset_span hz)
    rw [Finset.card_insert_of_notMem hx]
    rcases hor with ⟨hn, hs⟩ | h
    · refine ⟨insert r S, R, hs, hR, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hn]; omega
      · rw [Finset.insert_union]; exact hxr
    · refine ⟨S, insert r R, hS, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h
        · exact hR _ hy
      · have := Finset.card_insert_le r R; omega
      · rw [Finset.union_insert]; exact hxr

end Hilbert16.Flags
