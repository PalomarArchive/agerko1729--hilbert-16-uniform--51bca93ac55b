module

public import Hilbert16.Passage.Targets

@[expose] public section

/-! The open region where the slope is large. Using all its components
avoids choosing the first crossing of a slope on either side. -/

noncomputable section

namespace Hilbert16.Defects.Rate

open Set Topology

variable {S : Set ℝ} (F : Rate S) {u v : ℝ}

lemma speed_drift (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (ht : 64 ≤ F.val u) :
    |Real.log (F.speed v) - Real.log (F.speed u)| ≤ (1/2:ℝ) * (F.val v - F.val u) := by
  have hsub := hs.ordConnected.out hu hv
  apply abs_difference_scaled (f := fun x => Real.log (F.speed x))
    (f' := fun x => F.acc x / F.speed x) huv
    (fun x hx => (F.second x (hsub hx)).log (F.speed_pos (hsub hx)).ne')
    (fun x hx => F.first x (hsub hx))
  intro x hx
  have hm := hsub hx
  have ht' := ht.trans (F.mono hs hu hm hx.1)
  have hh : eighth (F.val x) ≤ Real.sqrt (F.val x) :=
    eighth_le_sqrt (F.pos hm).le (F.pos hm).le (le_self_pow₀ (by linarith) (by norm_num))
  have he := Real.sq_sqrt (F.pos hm).le
  have h : 8 ≤ Real.sqrt (F.val x) := by nlinarith [Real.sqrt_nonneg (F.val x)]
  nlinarith [F.acc_speed hm,F.lower x hm]

/-- Uniform bound in the forward direction and on the short segment
to the left, where the real coordinate can lose three units. -/
lemma log_drift (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (htu : 64 ≤ F.val u) (htv : 64 ≤ F.val v) {k : ℝ} (hp : 0 ≤ k) (hk : k ≤ 1/2)
    (hf : F.val u - 3 ≤ F.val v) :
    Real.log (F.speed v) - Real.log (F.speed u) ≤ (1-k) * (F.val v - F.val u) + 5 := by
  rcases le_total u v with h | h
  · have he := le_of_abs_le (F.speed_drift hs hu hv h htu)
    have hm := F.mono hs hu hv h
    nlinarith
  have he := neg_le_of_abs_le (F.speed_drift hs hv hu h htv)
  have hm := F.mono hs hv hu h
  nlinarith

end Hilbert16.Defects.Rate

namespace Hilbert16.Flags.Layout.Passage

open Set Topology Filter

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ}

/-- The constants for the tube are fixed with the flag. -/
def κ := fixedExponent H.M / 2
def span := 4 / H.κ
def steep := 8 * H.span

lemma κ_pos : 0 < H.κ := half_pos (fixed_pos _)
lemma κ_small : H.κ ≤ 1/4 := by unfold κ; linarith [fixed_one H.M]
lemma span_eq : H.κ * H.span = 4 := by unfold span; field_simp [H.κ_pos.ne']
lemma span_large : 16 ≤ H.span := by unfold span; rw [le_div_iff₀ H.κ_pos]; linarith [H.κ_small]
lemma steep_pos : 0 < H.steep := by unfold steep; linarith [H.span_large]

def cross (z : ℂ) := L.speedAt a b i z.re - H.steep * L.rate a b (prev i) z.re
def height (_H : L.Passage a b i G) (z : ℂ) := |z.im| * L.rate a b i z.re

def window (d : ℝ) := {z : ℂ | d < z.re ∧ H.height z < H.span ∧ 0 < H.cross z}
def closedWindow (d : ℝ) := {z : ℂ | d ≤ z.re ∧ H.height z ≤ H.span ∧ 0 ≤ H.cross z}

lemma controls (hd : -H.B ≤ d) {z : ℂ} (hz : d ≤ z.re) :
    ContinuousAt H.height z ∧ ContinuousAt H.cross z := by
  have hu (j) : ContinuousAt (fun w : ℂ => L.rate a b j w.re) z :=
    ((H.along.track.value j z.re (hd.trans hz)).second.continuousAt.comp Complex.continuous_re.continuousAt)
  exact ⟨Complex.continuous_im.continuousAt.abs.mul (hu i),
    ((hu i).sub (hu (prev i))).sub (continuousAt_const.mul (hu _))⟩

lemma window_open (hd : -H.B ≤ d) : IsOpen (H.window d) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨ha,hb⟩ := H.controls hd hz.1.le
  exact (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hz.1).and
    ((ha.eventually_lt continuousAt_const hz.2.1).and (continuousAt_const.eventually_lt hb hz.2.2))

lemma window_closure (hd : -H.B ≤ d) : closure (H.window d) ⊆ H.closedWindow d := by
  let S := {z : ℂ | d ≤ z.re}
  have hs : IsClosed S := isClosed_le continuous_const Complex.continuous_re
  have ha : ContinuousOn (fun z => (H.height z,H.cross z)) S :=
    fun z hz => ((H.controls hd hz).1.prodMk (H.controls hd hz).2).continuousWithinAt
  have hb : IsClosed (H.closedWindow d) :=
    ha.preimage_isClosed_of_isClosed hs (isClosed_Iic.prod isClosed_Ici)
  exact closure_minimal (fun z hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hb

lemma window_frontier (hd : -H.B ≤ d) (hz : z ∈ frontier (H.window d)) :
    z.re = d ∨ H.height z = H.span ∨ H.cross z = 0 := by
  obtain ⟨hu,hv,hc⟩ := H.window_closure hd (frontier_subset_closure hz)
  rw [(H.window_open hd).frontier_eq] at hz
  rcases hu.eq_or_lt with he | hu
  · exact .inl he.symm
  rcases hv.eq_or_lt with he | hv
  · exact .inr (.inl he)
  exact .inr (.inr (le_antisymm (le_of_not_gt fun he => hz.2 ⟨hu,hv,he⟩) hc))

lemma window_slope (hd : -H.B ≤ d) (hz : z ∈ H.closedWindow d) :
    4 * |z.im| * L.rate a b (prev i) z.re ≤ 1 := by
  have hm : 0 < L.rate a b (prev i) z.re := (H.along.track.log _).speed_pos (hd.trans hz.1)
  have hh := hz.2.1
  have he := hz.2.2
  unfold height at hh
  unfold cross steep speedAt at he
  have hv := abs_nonneg z.im
  apply le_of_mul_le_mul_left _ (show 0 < H.span by linarith [H.span_large])
  linarith only [hh,mul_nonneg he hv,mul_nonneg hv hm.le,H.span_large]

end Hilbert16.Flags.Layout.Passage

