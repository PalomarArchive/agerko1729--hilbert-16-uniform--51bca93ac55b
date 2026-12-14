module

public import Hilbert16.Insertion.Total
public import Hilbert16.Flags.RateBounds

@[expose] public section

/-!
# Preservation of saturation under motion of ordinary variables

Scale ratios between two ordinary states need not be
bounded. Descending to a leading child in a height test
reduces the comparison to two unchanged free scales.
-/

noncomputable section
open Filter Function Set Asymptotics Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l k : Filter α} {f : Frame α} {n : ℕ}

structure Motion (M : Layout f l n) (k : Filter α) : Prop where
  grows : ∀ i, Tendsto (M.scale i) k atTop
  less : ∀ i j, i < j → M.scale i =o[k] M.scale j
  ordinary : ∀ z ∈ f.ordinary, ∃ b, Tendsto z k (𝓝 b)
  below : ∀ i j, ¬ M.dep i → ¬ M.dep j → Below k (M.scale i) (M.scale j) → Below l (M.scale i) (M.scale j)
  log_small : ∀ i j, ¬ M.dep i → ¬ M.dep j → M.anchorLog i =o[l] M.scale j → M.anchorLog i =o[k] M.scale j

namespace Motion
variable {M : Layout f l n} (T : Motion M k) {i j : Fin (n+1)}
include T

theorem small {x y : α → ℝ} (hx : x ∈ f.scales) (hy : y ∈ f.scales) (h : x =o[l] y) : x =o[k] y := by
  obtain ⟨i,hi⟩ := M.index.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := M.index.surjective ⟨y,hy⟩
  have hi' : M.scale i = x := congrArg Subtype.val hi
  have hj' : M.scale j = y := congrArg Subtype.val hj
  rw [← hi',← hj'] at h ⊢
  exact T.less i j ((M.order i j).mpr h)

theorem valid : f.Valid k := by
  refine ⟨⟨?_,?_⟩,M.valid.dep,T.ordinary,fun z hz => ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := M.index.surjective ⟨x,hx⟩
    simpa only [Layout.scale,hi] using T.grows i
  · intro x hx y hy h
    exact (M.valid.scales.order x hx y hy h).imp (T.small hx hy) (T.small hy hx)
  refine Submodule.span_mono ?_ (M.valid.triangular _ hz)
  rintro x ((⟨hx,he⟩ | hx) | hx)
  · exact .inl (.inl ⟨hx,T.small hx (M.valid.dep hz) he⟩)
  · exact .inl (.inr hx)
  exact .inr hx

theorem remainder (h : M.dep i) : (M.anchorLog i - M.coeff i (M.child i) • M.scale (M.child i))
    =o[k] M.scale (M.child i) := by
  have ha : ∃ b, Tendsto (M.background i) k (𝓝 b) := by
    unfold Layout.background
    rw [dite_eq_left h]
    refine tendsto_of_span ?_ (M.eqn _ h).affine
    rintro z (rfl | hz)
    · exact ⟨1,tendsto_const_nhds⟩
    exact T.ordinary _ hz
  rw [M.relation h]
  exact dominant_sum (littleO_of_bounded (isBigO_const_of_tendsto ha.choose_spec one_ne_zero) (T.grows _))
    (fun j hj hc => T.less _ _ ((M.coeff_le_child hc).lt_of_ne hj))

theorem child (h : M.dep i) : SameHeight k (M.scale i) (M.scale (M.child i)) :=
  sameHeight_of_log (T.grows _) (T.grows _) (T.less _ _ (M.child_lt h)) (bound_of_remainder (T.remainder h))

theorem height : SameHeight k (M.scale i) (M.scale j) → M.block i j := by
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    by_cases hi : M.dep i
    · intro he
      have h := (sameHeight_equivalence k).trans ((sameHeight_equivalence k).symm (T.child hi)) he
      exact (sameHeight_equivalence l).trans (M.child_block hi) (ih _ (M.child_lt hi) h)
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro he
      by_cases hj : M.dep j
      · have h := (sameHeight_equivalence k).trans he (T.child hj)
        exact (sameHeight_equivalence l).trans (ih _ (M.child_lt hj) h)
          ((sameHeight_equivalence l).symm (M.child_block hj))
      exact ⟨T.below _ _ hi hj he.1,T.below _ _ hj hi he.2⟩

theorem saturated [l.NeBot] : f.Saturated k := by
  intro u hu v hv hb
  obtain ⟨i,hi⟩ := M.index.surjective ⟨u,M.valid.dep hu⟩
  obtain ⟨j,hj⟩ := M.index.surjective ⟨v,(Finset.mem_sdiff.mp hv).1⟩
  have hi' : M.scale i = u := congrArg Subtype.val hi
  have hj' : M.scale j = v := congrArg Subtype.val hj
  have hd : M.dep i := by change M.scale i ∈ _; rwa [hi']
  have he : ¬ M.dep j := by change M.scale j ∉ _; rw [hj']; exact (Finset.mem_sdiff.mp hv).2
  rw [← hi',← hj'] at hb ⊢
  have hh := T.height hb
  have ha : M.anchorLog j =o[k] M.scale (M.child i) := by
    by_cases hc : M.dep (M.child i)
    · have hq := (sameHeight_equivalence l).trans ((sameHeight_equivalence l).symm (M.child_block hd)) hh
      exact (log_littleO (T.grows j)).trans (T.less _ _ (M.free_below hc he hq))
    exact T.log_small _ _ he hc ((M.separated_log hd he hh).trans_isBigO (M.log_bigO_child hd))
  exact ha.trans_isBigO (controls_of_remainder (M.coeff_pos hd) (T.grows _) (T.remainder hd)).2

def equation (d : α → ℝ) (hd : d ∈ f.dependent) : Frame.Equation f k d where
  coeff := (M.eqn _ hd).coeff
  background := (M.eqn _ hd).background
  child := (M.eqn _ hd).child
  positive := (M.eqn _ hd).positive
  height := by
    obtain ⟨i,hi⟩ := M.index.surjective ⟨d,M.valid.dep hd⟩
    have he : M.scale i = d := congrArg Subtype.val hi
    subst d
    exact M.scale_child hd ▸ T.child hd
  smaller := T.small (M.eqn _ hd).child.2 (M.valid.dep hd) (M.eqn _ hd).smaller
  leading y hy hc he := T.small hy (M.eqn _ hd).child.2 ((M.eqn _ hd).leading y hy hc he)
  affine := (M.eqn _ hd).affine
  converges := by
    refine tendsto_of_span ?_ (M.eqn _ hd).affine
    rintro z (rfl | hz)
    · exact ⟨1,tendsto_const_nhds⟩
    exact T.ordinary _ hz
  identity := (M.eqn _ hd).identity
  remainder := by
    obtain ⟨i,hi⟩ := M.index.surjective ⟨d,M.valid.dep hd⟩
    have he : M.scale i = d := congrArg Subtype.val hi
    subst d
    have hh := T.remainder hd
    simp only [Layout.coeff,dite_eq_left hd,M.scale_child hd] at hh
    exact hh

def orderedLayout [l.NeBot] [k.NeBot] (hd : f.HeightOrder k) : Layout f k n where
  valid := T.valid
  saturation := T.saturated
  heights := hd
  index := M.index
  order := by
    refine fun i j => ⟨T.less i j,fun he => ?_⟩
    have hn := not_littleO_self (T.grows i)
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hij
    · exact (hn he).elim
    · exact (hn (he.trans (T.less _ _ hji))).elim
  eqn := T.equation

def layout [l.NeBot] [k.NeBot] (hd : f.Decided k) : Layout f k n :=
  T.orderedLayout hd.heightOrder

end Motion
end Hilbert16.Insertion
