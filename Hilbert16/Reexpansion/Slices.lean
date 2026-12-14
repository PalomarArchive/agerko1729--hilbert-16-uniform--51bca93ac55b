module

public import Hilbert16.Reexpansion.Lifts

@[expose] public section

/-!
# Re-expansion on fixed free slices (§8.89)

The perturbation of the free input comes from the corrected
hit. The ordinary input here is independent of that hit.
Only the free derivative is charged on the short segment.
-/

noncomputable section
open Filter Set Function Metric Topology
namespace Hilbert16.Reexpansion
open Elimination
variable (D : Box) (L : HitFloor)

abbrev sliced := L.pull (tendsto_fst : Tendsto Prod.fst D.slices atTop)
abbrev double := lifts (sliced D L)

def forget (p : ℕ × (ℕ × D.Y)) := (p.1,p.2.1)

theorem forget_limit : Tendsto (forget D) (depths D.slices) (depths atTop) := by
  intro s hs
  refine (at_depth _).mpr ?_
  exact ((at_depth _).mp hs).mono fun _ h => tendsto_fst.eventually h

def moved (q : ℕ × ℕ → D.X × D.Y) (p : ℕ × (ℕ × D.Y)) := ((q (forget D p)).1,p.2.2)

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D L}

def freeMap (f : ℕ → D.X × D.Y → E) (p : ℕ × (ℕ × D.Y)) (x : D.X) := f p.1 (x,p.2.2)

structure Slopes (D : Box) (L : HitFloor) (f : ℕ → D.X × D.Y → E) : Prop where
  bound : ∃ N : ℕ, ∃ C : ℕ × (ℕ × D.Y) → ℝ, (double D L).Moderate C ∧
    ∀ᶠ p in depths D.slices, ∀ x ∈ closedBall (D.x p.2.1) (L.r p.2.1 ^ N),
      DifferentiableAt ℝ (freeMap f p) x ∧ ‖fderiv ℝ (freeMap f p) x‖ ≤ C p

structure Sample (D : Box) (L : HitFloor) (f : ℕ → D.X × D.Y → E) (g : ℕ × D.Y → E) : Prop where
  error : (double D L).Negligible (fun p => f p.1 (D.slice p.2) - g p.2)
  slopes : Slopes D L f

variable {q : ℕ × ℕ → D.X × D.Y} {f : ℕ → D.X × D.Y → E} {g : ℕ × D.Y → E}
  (hq : (lifts L).Negligible (fun p => q p - D.atHit p.2))

include hq

theorem free_shift : (double D L).Negligible (fun p => (moved D q p).1 - D.x p.2.1) :=
  (hq.pull (forget_limit D)).of_le (Eventually.of_forall fun p =>
    norm_fst_le (q (forget D p) - D.atHit p.2.1))

theorem Slopes.move (hs : Slopes D L f) :
    (double D L).Negligible (fun p => f p.1 (moved D q p) - f p.1 (D.slice p.2)) := by
  let x := fun p => (moved D q p).1
  let y := fun p : ℕ × (ℕ × D.Y) => D.x p.2.1
  obtain ⟨N,C,hc,h⟩ := hs.bound
  have he : (double D L).Negligible (fun p => x p - y p) := free_shift hq
  have hd : Step (double D L) x y (freeMap f) := by
    refine ⟨C,hc,?_⟩
    filter_upwards [h,he N,(double D L).pos] with p h he hp
    have hx : x p ∈ closedBall (y p) (L.r p.2.1 ^ N) := by rw [mem_closedBall,dist_eq_norm]; exact he
    have hu := (convex_closedBall (y p) (L.r p.2.1 ^ N)).segment_subset hx
      (mem_closedBall_self (pow_nonneg hp.le _))
    exact fun z hz => h z (hu hz)
  exact hd.move he

theorem Sample.correct (hs : Sample D L f g) :
    (double D L).Negligible (fun p => f p.1 (moved D q p) - g p.2) :=
  ((hs.slopes.move hq).add hs.error).congr (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)

theorem Sample.lim (hs : Sample D L f g) {b : E} (hg : Tendsto g D.slices (𝓝 b)) :
    ∀ᶠ n in atTop, Tendsto (fun t => f n (moved D q (n,t))) D.slices (𝓝 b) := by
  filter_upwards [fixed_zero (hs.correct hq)] with n hn
  simpa only [Box.slices,sub_add_cancel,zero_add] using hn.add hg

variable {u : ℕ → D.Scalar} {v w : ℕ × D.Y → ℝ}

theorem Sample.divided (hs : Sample D L u v) (hw : (sliced D L).Visible w) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 D.b, Tendsto (fun t => (u n (moved D q (n,t))-v t) / w t^k)
      (atTop ×ˢ 𝓝 y) (𝓝 0) :=
  nearby_zero ((hs.correct hq).div ((hw.pow k).pull (anchors D.slices)))

theorem Sample.relative (hs : Sample D L u w) (hw : (sliced D L).Visible w) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 D.b, Tendsto (fun t => u n (moved D q (n,t)) / w t)
      (atTop ×ˢ 𝓝 y) (𝓝 1) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hw.nonzero
  filter_upwards [hs.divided hq hw 1] with n hn
  filter_upwards [hn,eventually_eventually_nhds.mpr hV] with y hy hv
  have ht := hy.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually hv] with t hu hv
  have hn : w t ≠ 0 := h ⟨hu,hv⟩
  rw [pow_one,sub_div,div_self hn,sub_add_cancel]

end Hilbert16.Reexpansion
