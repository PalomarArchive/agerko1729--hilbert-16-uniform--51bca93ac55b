module

public import Hilbert16.Defects.Transport

@[expose] public section

/-! Central comparisons for a later leading index (§5.13, Step 4). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} (τ h J : Rate S) {u v C q : ℝ}

/-- Transport along the shorter of the actual interval and the logarithmic
shift. With this version the proof never leaves the interval between the
defect point u and the target v. -/
theorem later_transport (hC : 0 ≤ C) (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hJ : ∀ x ∈ S, τ.val x = h.val x + J.val x)
    (hq : 0 < q) (hq' : q ≤ 1) (hspeed : J.speed u ≤ q * τ.speed u)
    (hshift : τ.val v - τ.val u ≤ C + Real.log q)
    (hwin : Real.log (1 + τ.val u ^ 2) ≤ Real.sqrt (τ.val u) / 8) :
    Real.exp (h.val v) ≤ Real.exp (C + Real.exp 2) * q * Real.exp (h.val u) := by
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq.le hq'
  have hsml : q * (-Real.log q) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at hh
    have hm := mul_le_mul_of_nonneg_left hh hq.le
    rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at hm
    linarith
  have hlen : -Real.log q ≤ Real.sqrt (τ.val u) / 8 := by
    rw [← Real.log_inv]
    refine (Real.log_le_log (by positivity) ?_).trans hwin
    have h₁ := (J.fast hu).trans hspeed
    rw [mul_comm] at h₁
    have h₂ := (div_le_iff₀ hq).mpr h₁
    rw [one_div] at h₂
    linarith [τ.upper_sq hu]
  suffices H : h.val v ≤ C + Real.exp 2 + Real.log q + h.val u by
    simpa [Real.exp_add, Real.exp_log hq] using Real.exp_le_exp.mpr H
  rcases le_total u v with huv | hvu
  · linarith [hJ u hu, hJ v hv, J.mono hs hu hv huv, Real.exp_pos 2]
  have hsub := hs.ordConnected.out hv hu
  let y := max (τ.val v) (τ.val u + Real.log q)
  have hy : y ∈ Icc (τ.val v) (τ.val u) :=
    ⟨le_max_left _ _, max_le (τ.mono hs hv hu hvu) (add_le_of_nonpos_right hlog)⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hvu
    (fun z hz => (τ.first z (hsub hz)).continuousAt.continuousWithinAt) hy
  have hts := hsub ht
  have hL : τ.val u - τ.val t ≤ -Real.log q := by
    rw [he]; unfold y
    linarith [le_max_right (τ.val v) (τ.val u + Real.log q)]
  have hR : τ.val t ≤ τ.val u + (C + Real.log q) := by
    rw [he]
    exact max_le (by linarith) (by linarith)
  have h₁ : J.val u ≤ τ.val u ^ 4 := by
    refine le_trans (show J.val u ≤ τ.val u by linarith [hJ u hu, h.pos hu]) ?_
    exact le_self_pow₀ (by linarith [τ.large u hu]) (by norm_num)
  have hgap : J.val u - J.val t ≤ Real.exp 2 := calc
    _ ≤ Real.exp 2 * (J.speed u / τ.speed u) * (τ.val u - τ.val t) :=
      gap_loss τ J hs hts hu ht.2 (hL.trans hlen) h₁
    _ ≤ Real.exp 2 * q * (-Real.log q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ (τ.speed_pos hu)).mpr hspeed)
        (Real.exp_pos _).le) hL (sub_nonneg.mpr (τ.mono hs hts hu ht.2)) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (Real.exp_pos _).le hsml
  linarith [h.mono hs hv hts ht.1, hJ u hu, hJ t hts]

end Hilbert16.Defects
