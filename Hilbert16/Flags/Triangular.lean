module

public import Hilbert16.Flags.Saturation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-!
# Triangular relations

Order at one sufficiently far anchor realizes the strict comparison on
the whole finite family. Thus arguments by induction on the size of a
scale only require a finite minimum.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} [l.NeBot]

theorem Separated.ordered (h : Separated l S) :
    ∃ a, ∀ x ∈ S, ∀ y ∈ S, x =o[l] y ↔ x a < y a := by
  have hm : ∀ᶠ a in l, ∀ x ∈ S, ∀ y ∈ S, x =o[l] y → x a < y a := by
    refine S.eventually_all.mpr fun x _ => S.eventually_all.mpr fun y hy => ?_
    by_cases hxy : x =o[l] y
    · exact (eventually_lt hxy (h.grows y hy)).mono fun _ ha _ => ha
    · exact Eventually.of_forall fun _ he => (hxy he).elim
  obtain ⟨a, ha⟩ := hm.exists
  refine ⟨a, fun x hx y hy => ⟨ha x hx y hy, fun he => ?_⟩⟩
  have hne : x ≠ y := fun heq => he.ne (congrFun heq a)
  exact (h.order x hx y hy hne).resolve_right fun hyx => he.not_gt (ha y hy x hx hyx)

theorem Separated.induct (h : Separated l S) {P : (α → ℝ) → Prop}
    (hp : ∀ x ∈ S, (∀ y ∈ S, y =o[l] x → P y) → P x) : ∀ x ∈ S, P x := by
  by_contra! hh
  obtain ⟨x, hx, hx'⟩ := hh
  obtain ⟨a, ha⟩ := h.ordered
  let T := S.filter (fun y => ¬ P y)
  obtain ⟨y, hy, hm⟩ := T.exists_min_image (fun z => z a) ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨hys, hyn⟩ := Finset.mem_filter.mp hy
  refine hyn (hp y hys (fun z hz hz' => ?_))
  by_contra hn
  exact ((ha z hz y hys).mp hz').not_ge (hm z (Finset.mem_filter.mpr ⟨hz, hn⟩))

namespace Frame

variable {f g : Frame α}

/-- Back substitution in the triangular relations. -/
theorem Valid.back_substitute (hf : f.Valid l) (P : Submodule ℝ (α → ℝ)) (h1 : 1 ∈ P)
    (hc : ∀ x ∈ f.coords, x ∈ P)
    (he : ∀ x ∈ f.dependent, log x ∈ P → x ∈ P) :
    Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) ≤ P := by
  have ho : ∀ x ∈ f.ordinary, x ∈ P := fun x hx => hc x (Finset.mem_union_right _ hx)
  have hs : ∀ x ∈ f.scales, x ∈ P := by
    refine hf.scales.induct fun x hx ih => ?_
    by_cases hdep : x ∈ f.dependent
    · refine he _ hdep (Submodule.span_le.mpr ?_ (hf.triangular x hdep))
      rintro y ((⟨hy, hy'⟩ | hy) | rfl)
      · exact ih y hy hy'
      · exact ho y hy
      · exact h1
    · exact hc x (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hdep⟩))
  exact Submodule.span_le.mpr fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ho x)

omit [l.NeBot] in
/-- Forward substitution of the logged values. -/
theorem Reaches.forward_substitute (h : Reaches l f g) (P : Submodule ℝ (α → ℝ))
    (h0 : ∀ x ∈ f.nodes, x ∈ P) (he : ∀ x ∈ g.dependent, x ∈ P → log x ∈ P) :
    ∀ x ∈ g.nodes, x ∈ P := by
  induction h with
  | refl _ => exact h0
  | @step k q x r _ hi _ ih =>
    have hh : ∀ y ∈ k.nodes, y ∈ P :=
      ih (fun y hy => he y (by rw [hi.dependent]; exact Finset.mem_insert_of_mem hy))
    have hlog : log x ∈ P := he _ (by simp [hi.dependent])
      (hh x (Finset.mem_union_left _ (Finset.mem_sdiff.mp hi.source).1))
    obtain ⟨c, hc, hcr⟩ := hi.change
    have hcr' : log x - c • r ∈ P := by
      refine Submodule.span_le.mpr ?_ hcr
      exact fun y hy => hh _ (Finset.mem_union_left _ hy.1)
    have hr : r ∈ P := by
      have hmem := P.sub_mem hlog hcr'
      rcases hc with rfl | rfl <;> simpa using hmem
    have heq : q.nodes = insert r k.nodes := by
      rcases hi.cases with ⟨_, hs, ho⟩ | ⟨hs, ho⟩ <;> simp [nodes, hs, ho]
    rw [heq, Finset.forall_mem_insert]
    exact ⟨hr, hh⟩

omit [l.NeBot] in
theorem Reaches.card_le (h : Reaches l f g) :
    g.free.card + g.ordinary.card ≤ f.free.card + f.ordinary.card := by
  induction h with
  | refl _ => exact le_rfl
  | @step k q x r _ hi _ ih =>
    have he := Finset.card_erase_add_one hi.source
    rcases hi.cases with ⟨_, _, ho⟩ | ⟨hs, ho⟩
    · rw [ho]
      have hle := (Finset.card_le_card hi.free).trans (Finset.card_insert_le r (k.free.erase x))
      omega
    · have hfree : q.free = k.free.erase x := by
        ext y
        simp [free, hs, hi.dependent, and_left_comm]
      rw [ho, hfree]
      have hle := Finset.card_insert_le r k.ordinary
      omega

end Frame
end Hilbert16.Flags
