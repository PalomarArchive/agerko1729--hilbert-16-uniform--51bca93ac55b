module

public import Hilbert16.Flags.SideSlope
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Good contours and side heights

We use the first nonnegative crossing, so enlarging a strip does
not change a height already constructed on a narrower strip.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

def crossing (θ : ℝ → ℝ) (y : ℝ) := sInf {t | 0 ≤ t ∧ θ t = y}

structure Turning (θ : ℝ → ℝ) (C D : ℝ) : Prop where
  range : Real.pi/2 < C
  rate : 0 < D
  center : θ 0 = 0
  diff : ∀ t ∈ Icc 0 (C/D), DifferentiableAt ℝ θ t
  slope : ∀ t ∈ Icc 0 (C/D), D/2 ≤ deriv θ t
  end_lower : Real.pi/2 < θ (min C 2 / D)
  end_upper : θ (min C 2 / D) ≤ 3*Real.pi/4

variable {θ S : ℝ → ℝ} {C D y : ℝ}

namespace Turning

variable (h : Turning θ C D)
include h

theorem end_pos : 0 < min C 2 / D :=
  div_pos (lt_min ((half_pos Real.pi_pos).trans h.range) two_pos) h.rate

theorem end_le : min C 2 / D ≤ C / D :=
  div_le_div_of_nonneg_right (min_le_left ..) h.rate.le

theorem continuous : ContinuousOn θ (Icc 0 (C/D)) :=
  fun t ht => (h.diff t ht).continuousAt.continuousWithinAt

theorem mono : StrictMonoOn θ (Icc 0 (C/D)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
    fun t ht => (half_pos h.rate).trans_le (h.slope t (interior_subset ht))

theorem hit (hy : y ∈ Ioc 0 (Real.pi/2)) :
    crossing θ y ∈ Ioo 0 (min C 2 / D) ∧ θ (crossing θ y) = y := by
  have he := h.end_le
  have hc := h.continuous.mono (Icc_subset_Icc_right he)
  have hl : θ 0 < y := by rw [h.center]; exact hy.1
  have hu := hy.2.trans_lt h.end_lower
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc h.end_pos.le hc ⟨hl.le,hu.le⟩
  have ht' : t ∈ Ioo 0 (min C 2 / D) :=
    ⟨lt_of_le_of_ne ht.1 (fun e => hl.ne (e ▸ heq)),
      lt_of_le_of_ne ht.2 (fun e => hu.ne' (e ▸ heq))⟩
  have hh : IsLeast {t | 0 ≤ t ∧ θ t = y} t := by
    refine ⟨⟨ht.1,heq⟩, fun v hv => le_of_not_gt fun hlt => ?_⟩
    exact (h.mono ⟨hv.1,hlt.le.trans (ht.2.trans he)⟩ ⟨ht.1,ht.2.trans he⟩ hlt).ne
      (hv.2.trans heq.symm)
  rw [crossing, hh.csInf_eq]
  exact ⟨ht',heq⟩

theorem hit_mem (hy : y ∈ Ioc 0 (Real.pi/2)) : crossing θ y ∈ Icc 0 (C/D) :=
  ⟨(h.hit hy).1.1.le, (h.hit hy).1.2.le.trans h.end_le⟩

theorem compare (hy : y ∈ Ioc 0 (Real.pi/2)) {t : ℝ} (ht : t ∈ Icc 0 (C/D)) :
    (θ t ≤ y ↔ t ≤ crossing θ y) ∧ (θ t < y ↔ t < crossing θ y) := by
  have hh := h.hit_mem hy
  have he := (h.hit hy).2
  have hle := h.mono.le_iff_le ht hh
  have hlt := h.mono.lt_iff_lt ht hh
  rw [he] at hle hlt
  exact ⟨hle,hlt⟩

theorem angle_nonneg {t : ℝ} (ht : t ∈ Icc 0 (C/D)) : 0 ≤ θ t := by
  rw [← h.center]
  exact h.mono.monotoneOn ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1

end Turning

def goodAngle (D ε : ℝ) := Real.arccos (ε/D)

def goodHeight (θ : ℝ → ℝ) (D ε : ℝ) := crossing θ (goodAngle D ε)

def rightHeight (θ : ℝ → ℝ) := crossing θ (Real.pi/2)

def sideHeight (S : ℝ → ℝ) := crossing S 0

variable {ε : ℝ}

theorem goodAngle_bounds (he : 0 < ε) (hd : 4*ε ≤ D) :
    Real.pi/4 ≤ goodAngle D ε ∧ goodAngle D ε < Real.pi/2 ∧
      D * Real.cos (goodAngle D ε) = ε := by
  have hd0 : 0 < D := by linarith
  have hc := div_pos he hd0
  have hc' : ε / D ≤ 1/4 := (div_le_iff₀ hd0).mpr (by linarith)
  have ht := Real.arccos_nonneg (ε/D)
  have hhi := Real.arccos_lt_pi_div_two.mpr hc
  have hcos := Real.cos_arccos (by linarith : -1 ≤ ε/D) (by linarith : ε/D ≤ 1)
  have hl := (cos_right_angle ht hhi.le).1
  rw [hcos] at hl
  unfold goodAngle
  refine ⟨by linarith [Real.pi_gt_three],hhi,?_⟩
  rw [hcos, mul_div_cancel₀ _ hd0.ne']

theorem goodAngle_mem (he : 0 < ε) (hd : 4*ε ≤ D) : goodAngle D ε ∈ Ioc 0 (Real.pi/2) :=
  ⟨(by positivity : 0 < Real.pi/4).trans_le (goodAngle_bounds he hd).1,
    (goodAngle_bounds he hd).2.1.le⟩

theorem rightAngle_mem : Real.pi/2 ∈ Ioc 0 (Real.pi/2) := ⟨half_pos Real.pi_pos,le_rfl⟩

structure SideSegment (θ S : ℝ → ℝ) (C D ε : ℝ) : Prop where
  turn : Turning θ C D
  epsilon : 0 < ε
  large : 4*ε ≤ D
  diff : ∀ t ∈ Icc 0 (C/D), DifferentiableAt ℝ S t
  below : ∀ t ∈ Icc 0 (C/D), θ t ≤ goodAngle D ε → 0 < S t
  right : ∀ t ∈ Icc 0 (C/D), θ t = Real.pi/2 → S t < 0
  slope : ∀ t ∈ Icc 0 (C/D), Real.pi/4 ≤ θ t → θ t ≤ 3*Real.pi/4 → deriv S t < 0

namespace SideSegment
variable (h : SideSegment θ S C D ε)
include h

theorem interval :
    0 < goodHeight θ D ε ∧ goodHeight θ D ε < rightHeight θ ∧ rightHeight θ < min C 2 / D := by
  have hh := goodAngle_mem h.epsilon h.large
  have hg := h.turn.hit hh
  have hr := h.turn.hit rightAngle_mem
  have hl := (h.turn.compare rightAngle_mem (h.turn.hit_mem hh)).2
  exact ⟨hg.1.1,hl.mp (hg.2.trans_lt (goodAngle_bounds h.epsilon h.large).2.1),hr.1.2⟩

theorem anti : StrictAntiOn S (Icc (goodHeight θ D ε) (min C 2 / D)) := by
  have he := h.turn.end_le
  have hgood := goodAngle_mem h.epsilon h.large
  have hg := h.turn.hit_mem hgood
  have hs : Icc (goodHeight θ D ε) (min C 2 / D) ⊆ Icc 0 (C/D) :=
    Icc_subset_Icc hg.1 he
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (h.diff _ (hs ht)).continuousAt.continuousWithinAt) fun t ht => ?_
  have ht := interior_subset ht
  have hlo := h.turn.mono.monotoneOn hg (hs ht) ht.1
  rw [(h.turn.hit hgood).2] at hlo
  exact h.slope t (hs ht) ((goodAngle_bounds h.epsilon h.large).1.trans hlo)
    ((h.turn.mono.monotoneOn (hs ht) ⟨h.turn.end_pos.le,he⟩ ht.2).trans h.turn.end_upper)

theorem sign_below {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ goodHeight θ D ε) : 0 < S t := by
  have hy := goodAngle_mem h.epsilon h.large
  have ht' : t ∈ Icc 0 (C/D) := ⟨ht, hle.trans (h.turn.hit_mem hy).2⟩
  exact h.below t ht' ((h.turn.compare hy ht').1.mpr hle)

theorem graph : sideHeight S ∈ Ioo (goodHeight θ D ε) (rightHeight θ) ∧ S (sideHeight S) = 0 := by
  obtain ⟨hg,hgr,hr⟩ := h.interval
  have hpos := h.sign_below hg.le le_rfl
  have hneg : S (rightHeight θ) < 0 :=
    h.right _ (h.turn.hit_mem rightAngle_mem) (h.turn.hit rightAngle_mem).2
  have hc : ContinuousOn S (Icc (goodHeight θ D ε) (rightHeight θ)) := fun t ht =>
    (h.diff _ ⟨hg.le.trans ht.1, ht.2.trans (hr.le.trans h.turn.end_le)⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' hgr.le hc ⟨hneg.le,hpos.le⟩
  have ht' : t ∈ Ioo (goodHeight θ D ε) (rightHeight θ) :=
    ⟨lt_of_le_of_ne ht.1 (fun e => hpos.ne' (e ▸ heq)), lt_of_le_of_ne ht.2 (fun e => hneg.ne (e ▸ heq))⟩
  have hh : IsLeast {t | 0 ≤ t ∧ S t = 0} t := by
    refine ⟨⟨hg.le.trans ht.1,heq⟩, fun v hv => le_of_not_gt fun hlt => ?_⟩
    by_cases hlo : v ≤ goodHeight θ D ε
    · exact (h.sign_below hv.1 hlo).ne' hv.2
    exact (h.anti ⟨(not_le.mp hlo).le,hlt.le.trans (ht.2.trans hr.le)⟩
      ⟨ht.1,ht.2.trans hr.le⟩ hlt).ne (heq.trans hv.2.symm)
  rw [sideHeight, crossing, hh.csInf_eq]
  exact ⟨ht',heq⟩

theorem sign {t : ℝ} (ht : t ∈ Icc 0 (min C 2/D)) :
    (0 < S t ↔ t < sideHeight S) ∧ (S t < 0 ↔ sideHeight S < t) := by
  obtain ⟨⟨hg,hr⟩,hz⟩ := h.graph
  by_cases hlo : t ≤ goodHeight θ D ε
  · have hpos := h.sign_below ht.1 hlo
    have hlt := hlo.trans_lt hg
    simp only [hpos,hlt,hpos.not_gt,hlt.not_gt,iff_self,and_self]
  have ht' : t ∈ Icc (goodHeight θ D ε) (min C 2/D) := ⟨(not_le.mp hlo).le,ht.2⟩
  have hs : sideHeight S ∈ Icc (goodHeight θ D ε) (min C 2/D) := ⟨hg.le,hr.le.trans h.interval.2.2.le⟩
  have h1 := h.anti.lt_iff_gt hs ht'
  have h2 := h.anti.lt_iff_gt ht' hs
  rw [hz] at h1 h2
  exact ⟨h1,h2⟩

end SideSegment
end Hilbert16.Flags
