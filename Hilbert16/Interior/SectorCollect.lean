module

public import Hilbert16.Interior.SectorJets

@[expose] public section

/-! # Common smooth replacement on both lateral sectors -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.Row
open Gevrey
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {b s u δ K X : ℝ}
    (H : Row J b s) {e : Bool} {z x : ℂ} {y : Y} {j n m : ℕ}

theorem collect (h : Envelope s u z x) (hz : z ∈ (half e b).region) (hy : y ∈ J)
    (D : Order K δ X) (hk : H.A/‖z‖ ≤ K/X) (hu : δ*X ≤ u) :
    ‖H.read e u z x y - Relative.approx (δ*X) H.column (z⁻¹,x,y)‖ ≤ 18*H.B*Real.exp (-(δ/8)*X) := by
  let j := lower δ X
  have hB := H.pos
  have ha := div_nonneg (zero_le_one.trans H.large) (norm_nonneg z)
  have hj : j ≤ upper δ X := Nat.cast_le.mp (D.left.le.trans D.right.le)
  have hK : H.A/‖z‖*j ≤ 1/2 := (mul_le_mul hk (Nat.cast_le.mpr hj) (by positivity) D.nonneg).trans D.ratio
  let w := fun i => H.column i (x,y)*z⁻¹^i
  have h' := H.inverse_error h hz hy (D.left.le.trans hu) hK
  have hm : major H.B (H.A/‖z‖) j ≤ H.B*Real.exp (-(δ/8)*X) :=
    (geometric hB.le ha hK le_rfl).trans (mul_le_mul_of_nonneg_left D.exp hB.le)
  have hc := mul_le_mul_of_nonneg_left ((decay_exp j).trans D.exp) hB.le
  have hh (i : ℕ) : ‖w i‖ ≤ major (2*H.B) (K/X) i := by
    unfold w
    rw [norm_mul,norm_pow,norm_inv]
    refine (mul_le_mul_of_nonneg_right (H.column_bound h.small hy i) (by positivity)).trans ?_
    have he : major (2*H.B) H.A i * ‖z‖⁻¹^i = major (2*H.B) (H.A/‖z‖) i := by
      unfold major; rw [div_eq_mul_inv,mul_pow]; ring
    rw [he]
    exact Relative.major_mono (by positivity) ha le_rfl hk i
  have he := D.optimal (by positivity : 0 ≤ 2*H.B) le_rfl hj (fun i _ => hh i)
  change ‖H.read e u z x y - sum w j‖ ≤ 2*major H.B (H.A/‖z‖) j + 8*H.B*decay j at h'
  change ‖truncate (δ*X) w-sum w j‖ ≤ _ at he
  change ‖H.read e u z x y - truncate (δ*X) w‖ ≤ _
  have ht := norm_sub_le_norm_sub_add_norm_sub (H.read e u z x y) (sum w j) (truncate (δ*X) w)
  rw [norm_sub_rev (sum w j)] at ht
  linarith

def fixed (n) : Relative.Column J (H.jet n) where
  C := H.B*(1/16)^n
  K := H.A
  base := zero_le_one.trans H.large
  pref := mul_nonneg H.pos.le (by positivity)
  hol := H.analytic n
  bound := H.coeff n

theorem freeze (hz : z ∈ (half e b).region) (hy : y ∈ J) (hn : (n:ℝ) ≤ ‖z‖)
    (D : Order K δ X) (hk : H.A/‖z‖ ≤ K/X) :
    ‖H.fn e n (z,y) - Relative.approx (δ*X) (H.jet n) (z⁻¹,y)‖ ≤
      5*(H.fixed n).C*Real.exp (-(δ/8)*X) := by
  let F := H.fixed n
  let j := lower δ X
  have hj : j ≤ upper δ X := Nat.cast_le.mp (D.left.le.trans D.right.le)
  have ha := div_nonneg (zero_le_one.trans H.large) (norm_nonneg z)
  have hK : H.A/‖z‖*j ≤ 1/2 := (mul_le_mul hk (Nat.cast_le.mpr hj) (by positivity) D.nonneg).trans D.ratio
  let w := fun i => H.jet n i y*z⁻¹^i
  have ht : growth s n z = 1 := by simp [growth,max_eq_left (div_le_one_of_le₀ hn (norm_nonneg _))]
  have hh := H.error e n j z hz y hy
  rw [ht,mul_one] at hh
  change ‖H.fn e n (z,y)-sum w j‖ ≤ major F.C (H.A/‖z‖) j at hh
  have hb := hh.trans ((geometric F.pref ha hK le_rfl).trans (mul_le_mul_of_nonneg_left D.exp F.pref))
  have hu i : ‖w i‖ ≤ major F.C (K/X) i := by
    refine (F.term (c:=z⁻¹) hy i).trans ?_
    rw [norm_inv,← div_eq_mul_inv]
    exact Relative.major_mono F.pref ha le_rfl hk i
  have he := D.optimal F.pref le_rfl hj (fun i _ => hu i)
  change ‖truncate (δ*X) w-sum w j‖ ≤ _ at he
  change ‖H.fn e n (z,y)-truncate (δ*X) w‖ ≤ 5*F.C*_
  have hv := norm_sub_le_norm_sub_add_norm_sub (H.fn e n (z,y)) (sum w j) (truncate (δ*X) w)
  rw [norm_sub_rev (sum w j)] at hv
  linarith

end Hilbert16.Transfer.Sector.Row

