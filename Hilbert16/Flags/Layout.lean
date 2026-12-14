module

public import Hilbert16.Flags.Leading
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Numbering the scales and their leading children

The paths are built from small to large. We number the scales in
that order, starting at zero. Thus index zero corresponds to the
last (smallest) scale of the manuscript.
-/

open Filter Asymptotics Set
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} {n : ℕ}

theorem Separated.enumerate [l.NeBot] (h : Separated l S) (hn : S.card = n) :
    ∃ e : Fin n ≃ S, ∀ i j, i < j ↔ (e i).val =o[l] (e j).val := by
  obtain ⟨a, ha⟩ := h.ordered
  let v := fun z : S => z.val a
  have hv : Function.Injective v := by
    intro x y he
    by_contra hn
    have hne : x.val ≠ y.val := fun h => hn (Subtype.ext h)
    rcases h.order x x.2 y y.2 hne with h | h
    · exact ((ha _ x.2 _ y.2).mp h).ne he
    · exact ((ha _ y.2 _ x.2).mp h).ne he.symm
  let ord : LinearOrder S := LinearOrder.lift' v hv
  let e := Fintype.orderIsoFinOfCardEq S (by simpa using hn : Fintype.card S = n)
  refine ⟨e.toEquiv, fun i j => ?_⟩
  change i < j ↔ (e i).val =o[l] (e j).val
  rw [ha _ (e i).2 _ (e j).2]
  exact (@OrderIso.lt_iff_lt _ _ _ ord.toPreorder e i j).symm

theorem gap_grows {x y : α → ℝ} (hx : Tendsto x l atTop) (hy : Tendsto y l atTop)
    (h : y =o[l] x) : Tendsto (log x - log y) l atTop := by
  have hp : ∀ᶠ a in l, 0 < y a ∧ 0 < x a :=
    (hy.eventually_gt_atTop 0).and (hx.eventually_gt_atTop 0)
  have hz : Tendsto (fun a => y a / x a) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_div_nhds_zero, hp.mono (fun _ h => div_pos h.1 h.2)⟩
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hz)).congr' ?_
  filter_upwards [hp] with a h
  simp [log, Real.log_div h.1.ne' h.2.ne']

/-- Compare growth up to a finite iteration of the exponential. This
form of the height ordering is preserved by small changes of anchor. -/
def Frame.HeightOrder (f : Frame α) (l : Filter α) :=
  ∀ x ∈ f.scales,∀ y ∈ f.scales,∀ k : ℕ,Below l x y ∨ (∀ᶠ a in l,Real.exp^[k] (y a) < x a)

theorem Frame.Decided.heightOrder {f : Frame α} (hd : f.Decided l) : f.HeightOrder l :=
  fun x hx y hy k => (hd x hx y hy k).imp_left (fun h => ⟨k,h⟩)

/-- An ordered saturated flag with a chosen equation at each dependent node. -/
structure Layout (f : Frame α) (l : Filter α) (n : ℕ) where
  valid : f.Valid l
  saturation : f.Saturated l
  heights : f.HeightOrder l
  index : Fin (n+1) ≃ f.scales
  order : ∀ i j, i < j ↔ (index i).val =o[l] (index j).val
  eqn : ∀ d ∈ f.dependent, Frame.Equation f l d

theorem Frame.Valid.layout [l.NeBot] {f : Frame α} (hv : f.Valid l)
    (hs : f.Saturated l) (hd : f.Decided l) (hne : f.scales.Nonempty) :
    ∃ n, Nonempty (Layout f l n) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  obtain ⟨e, he⟩ := hv.scales.enumerate hn
  exact ⟨n, ⟨hv, hs, hd.heightOrder, e, he, fun _ h => Classical.choice (hv.equation h)⟩⟩

namespace Layout

variable {f : Frame α} (L : Layout f l n) {i j k : Fin (n+1)}

abbrev scale (i : Fin (n+1)) : α → ℝ := (L.index i).val
abbrev anchorLog (i : Fin (n+1)) : α → ℝ := log (L.scale i)
abbrev dep (i : Fin (n+1)) : Prop := L.scale i ∈ f.dependent
abbrev block (i j : Fin (n+1)) : Prop := SameHeight l (L.scale i) (L.scale j)

def child (i : Fin (n+1)) : Fin (n+1) :=
  if h : L.dep i then L.index.symm (L.eqn _ h).child else i

def coeff (i j : Fin (n+1)) : ℝ :=
  if h : L.dep i then (L.eqn _ h).coeff (L.scale j) else 0

def background (i : Fin (n+1)) : α → ℝ :=
  if h : L.dep i then (L.eqn _ h).background else 0

theorem grows (i : Fin (n+1)) : Tendsto (L.scale i) l atTop :=
  L.valid.scales.grows _ (L.index i).2

theorem grows_anchorLog (i : Fin (n+1)) : Tendsto (L.anchorLog i) l atTop :=
  grows_log (L.grows i)

theorem grows_gap (h : i < j) : Tendsto (L.anchorLog j - L.anchorLog i) l atTop :=
  gap_grows (L.grows j) (L.grows i) ((L.order i j).mp h)

theorem ordered (h : i ≤ j) : L.scale i ≤ᶠ[l] L.scale j := by
  rcases h.eq_or_lt with rfl | h
  · exact .rfl
  · exact (eventually_lt ((L.order _ _).mp h) (L.grows j)).mono fun _ h => h.le

theorem block_between (h : L.block i k) (hij : i ≤ j) (hjk : j ≤ k) : L.block i j :=
  h.between (L.ordered hij) (L.ordered hjk)

theorem scale_child (hi : L.dep i) : L.scale (L.child i) = (L.eqn _ hi).child.val := by
  simp [scale, child, hi]

theorem child_lt (hi : L.dep i) : L.child i < i := by
  apply (L.order _ _).mpr
  change L.scale _ =o[l] L.scale _
  rw [L.scale_child hi]
  exact (L.eqn _ hi).smaller

theorem child_block (hi : L.dep i) : L.block i (L.child i) := by
  unfold block
  rw [L.scale_child hi]
  exact (L.eqn _ hi).height

theorem zero_free : ¬ L.dep 0 := fun hi => (L.child_lt hi).not_ge (Fin.zero_le _)

theorem separated_log (hi : L.dep i) (hj : ¬ L.dep j) (hb : L.block i j) :
    L.anchorLog j =o[l] L.anchorLog i :=
  L.saturation _ hi _ (Finset.mem_sdiff.mpr ⟨(L.index j).2, hj⟩) hb

theorem free_below [l.NeBot] (hi : L.dep i) (hj : ¬ L.dep j) (hb : L.block i j) : j < i := by
  by_contra! h
  exact not_littleO_self (L.grows_anchorLog i)
    ((log_bigO_of_le (L.grows i) (L.ordered h)).trans_isLittleO (L.separated_log hi hj hb))

theorem coeff_pos (hi : L.dep i) : 0 < L.coeff i (L.child i) := by
  rw [coeff, dite_eq_left hi, L.scale_child hi]
  exact (L.eqn _ hi).positive

theorem coeff_le_child (h : L.coeff i j ≠ 0) : j ≤ L.child i := by
  by_cases hi : L.dep i
  swap
  · simp [coeff, hi] at h
  rw [coeff, dite_eq_left hi] at h
  by_cases he : j = L.child i
  · exact he.le
  have hne : L.scale j ≠ (L.eqn _ hi).child.val := by
    rw [← L.scale_child hi]
    exact fun he' => he (L.index.injective (Subtype.ext he'))
  apply le_of_lt
  apply (L.order _ _).mpr
  change L.scale _ =o[l] L.scale _
  rw [L.scale_child hi]
  exact (L.eqn _ hi).leading _ (L.index j).2 h hne

theorem relation (hi : L.dep i) :
    L.anchorLog i = (∑ j, L.coeff i j • L.scale j) + L.background i := by
  simp only [coeff, background, dite_eq_left hi]
  have he := (L.eqn _ hi).identity
  rw [← Finset.sum_coe_sort f.scales] at he
  rw [← L.index.sum_comp] at he
  exact he

theorem log_bigO_child (hi : L.dep i) : L.anchorLog i =O[l] L.scale (L.child i) := by
  rw [L.scale_child hi]
  have hh := (L.eqn _ hi).remainder.isBigO.add
    ((isBigO_refl (L.eqn _ hi).child.val l).const_smul_left ((L.eqn _ hi).coeff (L.eqn _ hi).child))
  simpa only [Pi.sub_apply, sub_add_cancel] using hh

end Layout
end Hilbert16.Flags
