module

public import Hilbert16.Flags.Existence

@[expose] public section

/-!
# Leading coefficients and children of dependent scales

Boundedness of an affine combination is equivalent to the vanishing
of all its scale coefficients. Applied to a triangular relation, the
first scale with nonzero coefficient has a positive coefficient and
belongs to the same height block as its parent.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α}

theorem littleO_of_bounded {b z : α → ℝ} (hb : b =O[l] fun _ => (1 : ℝ))
    (hz : Tendsto z l atTop) : b =o[l] z :=
  hb.trans_isLittleO ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hz)

theorem ratio_of_remainder {x z : α → ℝ} {c : ℝ} (hz : Tendsto z l atTop)
    (hr : (x - c • z) =o[l] z) : Tendsto (fun a => x a / z a) l (𝓝 c) := by
  have h := hr.tendsto_div_nhds_zero.add_const c
  rw [zero_add] at h
  refine h.congr' ((hz.eventually_gt_atTop 0).mono fun a ha => ?_)
  simp [sub_div, ha.ne']

theorem positive_coefficient [l.NeBot] {x z : α → ℝ} {c : ℝ}
    (hx : Tendsto x l atTop) (hz : Tendsto z l atTop) (hc : c ≠ 0)
    (hr : (x - c • z) =o[l] z) : 0 < c := by
  have h : 0 ≤ c := ge_of_tendsto (ratio_of_remainder hz hr)
    ((hx.eventually_ge_atTop 0).and (hz.eventually_ge_atTop 0) |>.mono
      fun _ h => div_nonneg h.1 h.2)
  exact lt_of_le_of_ne h hc.symm

/-- Real linear combinations are controlled by the largest scale with
nonzero coefficient. -/
theorem Separated.leading [l.NeBot] (hs : Separated l S) (c : (α → ℝ) → ℝ)
    (b : α → ℝ) (hb : b =O[l] fun _ => (1 : ℝ)) (hc : ∃ z ∈ S, c z ≠ 0) :
    ∃ z ∈ S, c z ≠ 0 ∧ (∀ y ∈ S, c y ≠ 0 → y ≠ z → y =o[l] z) ∧
      ((∑ y ∈ S, c y • y) + b - c z • z) =o[l] z := by
  obtain ⟨a, ha⟩ := hs.ordered
  let T := S.filter (fun z => c z ≠ 0)
  obtain ⟨x, hx, hx'⟩ := hc
  obtain ⟨z, hz, hm⟩ := T.exists_max_image (fun y => y a) ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨hzs, hzc⟩ := Finset.mem_filter.mp hz
  have he : ∀ y ∈ S, c y ≠ 0 → y ≠ z → y =o[l] z := by
    intro y hy hc hne
    refine (hs.order y hy z hzs hne).resolve_right fun h => ?_
    exact ((ha z hzs y hy).mp h).not_ge (hm y (Finset.mem_filter.mpr ⟨hy, hc⟩))
  refine ⟨z, hzs, hzc, he, ?_⟩
  have hsum : (∑ y ∈ S.erase z, c y • y) =o[l] z := by
    refine IsLittleO.sum fun y hy => ?_
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    by_cases hc' : c y = 0
    · rw [hc', zero_smul]; exact isLittleO_zero _ _
    · exact (he y hy hc' hne).const_smul_left _
  rw [← Finset.sum_erase_add _ _ hzs, add_right_comm, add_sub_cancel_right]
  exact hsum.add (littleO_of_bounded hb (hs.grows z hzs))

/-- Last assertion of Lemma 4.1, also for affine combinations
in any separated flag. -/
theorem Separated.bounded_iff [l.NeBot] (hs : Separated l S) (c : (α → ℝ) → ℝ)
    (b : α → ℝ) (hb : b =O[l] fun _ => (1 : ℝ)) :
    ((∑ y ∈ S, c y • y) + b) =O[l] (fun _ => (1 : ℝ)) ↔ ∀ z ∈ S, c z = 0 := by
  constructor
  · intro hh
    by_contra! he
    obtain ⟨z, hz, hc, _, hr⟩ := hs.leading c b hb he
    exact hc (tendsto_nhds_unique (ratio_of_remainder (hs.grows z hz) hr)
      (littleO_of_bounded hh (hs.grows z hz)).tendsto_div_nhds_zero)
  · intro h
    rw [Finset.sum_eq_zero (fun z hz => by rw [h z hz, zero_smul]), zero_add]
    exact hb

theorem sameHeight_of_log {x y : α → ℝ} (hx : Tendsto x l atTop) (hy : Tendsto y l atTop)
    (h : y =o[l] x) (hlog : log x =O[l] y) : SameHeight l x y := by
  have hexp : Tendsto (Real.exp ∘ y) l atTop := Real.tendsto_exp_atTop.comp hy
  have h' : y =o[l] (Real.exp ∘ y) :=
    (log_littleO hexp).congr_left fun _ => Real.log_exp _
  refine ⟨⟨2, ?_⟩, Below.of_le ((eventually_lt h hx).mono fun _ h => h.le)⟩
  filter_upwards [hx.eventually_gt_atTop 0, eventually_lt (hlog.trans_isLittleO h') hexp]
    with a ha he
  exact (Real.log_le_iff_le_exp ha).mp he.le

namespace Frame

variable {f : Frame α} {d : α → ℝ}

/-- Expand a triangular relation with explicit coefficients and a
background affine in the ordinary coordinates. -/
theorem Valid.expansion (hf : f.Valid l) (hd : d ∈ f.dependent) :
    ∃ (c : (α → ℝ) → ℝ) (b : α → ℝ), (∀ y, c y ≠ 0 → y ∈ f.scales ∧ y =o[l] d) ∧
      b ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ))) ∧
      (∃ a, Tendsto b l (𝓝 a)) ∧ log d = (∑ y ∈ f.scales, c y • y) + b := by
  let T := f.scales.filter (fun y => y =o[l] d)
  let B := insert 1 (↑f.ordinary : Set (α → ℝ))
  have he : f.lower l d = ↑T ∪ B := by ext y; simp [lower, T, B]
  have ht := hf.triangular d hd
  rw [he, Submodule.span_union, Submodule.mem_sup] at ht
  obtain ⟨u, hu, b, hb, hsum⟩ := ht
  obtain ⟨c, hc, hcu⟩ := Submodule.mem_span_finset.mp hu
  have hcb : ∃ a, Tendsto b l (𝓝 a) := by
    refine tendsto_of_span ?_ hb
    rintro z (rfl | hz)
    · exact ⟨1, tendsto_const_nhds⟩
    · exact hf.ordinary z hz
  refine ⟨c, b, fun y hy => Finset.mem_filter.mp (hc hy), hb, hcb, ?_⟩
  rw [← hsum, ← hcu, Finset.sum_subset (Finset.filter_subset _ _)]
  intro y _ hy
  have hy' : c y = 0 := by by_contra hn; exact hy (hc hn)
  rw [hy', zero_smul]

/-- The full triangular equation of a dependent node, including the
actual coefficient of the leading scale in that equation. -/
structure Equation (f : Frame α) (l : Filter α) (d : α → ℝ) where
  coeff : (α → ℝ) → ℝ
  background : α → ℝ
  child : ↥f.scales
  positive : 0 < coeff child
  height : SameHeight l d child
  smaller : (child.val) =o[l] d
  leading : ∀ y ∈ f.scales, coeff y ≠ 0 → y ≠ child → y =o[l] child.val
  affine : background ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))
  converges : ∃ b, Tendsto background l (𝓝 b)
  identity : log d = (∑ y ∈ f.scales, coeff y • y) + background
  remainder : (log d - coeff child • child.val) =o[l] child.val

theorem Valid.equation [l.NeBot] (hf : f.Valid l) {d} (hd : d ∈ f.dependent) :
    Nonempty (Equation f l d) := by
  obtain ⟨c, b, hs, hba, ⟨a, hb⟩, he⟩ := hf.expansion hd
  have hg := hf.scales.grows d (hf.dep hd)
  have hc : ∃ z ∈ f.scales, c z ≠ 0 := by
    by_contra! hh
    rw [Finset.sum_eq_zero (fun z hz => by rw [hh z hz, zero_smul]), zero_add] at he
    exact not_tendsto_nhds_of_tendsto_atTop (grows_log hg) _ (he.symm ▸ hb)
  obtain ⟨z, hz, hc', hlead, hr⟩ := hf.scales.leading c b
    (isBigO_const_of_tendsto hb one_ne_zero) hc
  rw [← he] at hr
  have hz' := hf.scales.grows z hz
  have hsmall := (hs z hc').2
  have hbound : log d =O[l] z := by
    have hh := hr.isBigO.add ((isBigO_refl z l).const_smul_left (c z))
    simpa only [Pi.sub_apply, sub_add_cancel] using hh
  exact ⟨⟨c, b, ⟨z,hz⟩, positive_coefficient (grows_log hg) hz' hc' hr,
    sameHeight_of_log hg hz' hsmall hbound, hsmall, hlead, hba, ⟨a,hb⟩, he, hr⟩⟩

/-- Lemma 4.3(c). A dependent node has a strictly smaller leading
child in the same block, and its logarithm has positive leading coefficient. -/
theorem Valid.leading_child [l.NeBot] (hf : f.Valid l) (hd : d ∈ f.dependent) :
    ∃ z ∈ f.scales, z =o[l] d ∧ SameHeight l d z ∧
      ∃ c : ℝ, 0 < c ∧ (log d - c • z) =o[l] z := by
  obtain ⟨p⟩ := hf.equation hd
  exact ⟨_, p.child.2, p.smaller, p.height, _, p.positive, p.remainder⟩

/-- Lemma 4.3(d). A last scale of a height block must be free. -/
theorem Valid.last_free [l.NeBot] (hf : f.Valid l) (hd : d ∈ f.scales)
    (hlast : ∀ z ∈ f.scales, SameHeight l d z → ¬ z =o[l] d) : d ∈ f.free := by
  refine Finset.mem_sdiff.mpr ⟨hd, fun h => ?_⟩
  obtain ⟨z, hz, hzd, hh, _⟩ := hf.leading_child h
  exact hlast _ hz hh hzd

end Frame
end Hilbert16.Flags
