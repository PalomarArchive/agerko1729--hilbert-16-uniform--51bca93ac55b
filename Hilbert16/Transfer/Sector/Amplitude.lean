module

public import Hilbert16.Transfer.Sector.Global
public import Hilbert16.Transfer.Sector.Rows

@[expose] public section

/-! The extra positive powers of a fixed charge contribute a
constant independent of the degree of the slow inputs. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

namespace Profile
variable {P : Plane} {D : Profile} {k C r s u : ℝ}

variable (D) {n : ℕ}

def reserve (k a : ℝ) (n : ℕ) := Real.exp (8*k*(a+1)^2+a + 10*k*(D.size+n))

lemma growth_high (hk : 1 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a)
    (hd : D.high ≤ s*n+a) (hz : z ∈ P.region) :
    D.high*Real.log (4*D.shift k (P.R z)/‖z‖) ≤
      8*k*(a+1)^2 + a + D.high + 8*k*n + s*n*Real.log (max 1 (n/‖z‖)) := by
  let r := P.R z
  let m := ‖z‖
  let x := 4*D.shift k r/m
  let y := max 1 (n/m)
  have hp := D.hpos
  have hK := zero_lt_one.trans_le hk
  have hr := P.big hz
  have hm : 0 < m := norm_pos_iff.mpr (P.nz hz)
  have hr' : r ≤ 2*m := P.sizeR z
  have hx : 1 ≤ x := by
    unfold x; rw [le_div_iff₀ hm,one_mul]
    exact hz.2.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have h₀ := zero_lt_one.trans_le hx
  have hy : 1 ≤ y := le_max_left _ _
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have he (u : ℝ) (h₁ : 8 ≤ u) (h₂ : 4*k*D.high ≤ u*m) : x ≤ u := by
    unfold x shift; rw [div_le_iff₀ hm]
    rcases le_total r (k*D.high) with h|h
    · rw [max_eq_right h,← mul_assoc]; exact h₂
    rw [max_eq_left h]
    linarith only [hr', mul_le_mul_of_nonneg_right h₁ hm.le]
  have hb : a * Real.log x ≤ 8*k*(a+1)^2 + D.high := by
    have hu : 8*k*(1+D.high) ≤ 8*k*(a+1)*(1+D.high/(a+1)) := by
      rw [mul_add _ 1 _,mul_add _ 1 _,mul_one,mul_one,mul_assoc (8*k),mul_div_cancel₀ _ (by positivity)]
      nlinarith
    have hv : x ≤ 8*k*(1+D.high) := by
      refine he _ (by nlinarith) ?_
      have h₁ : (1:ℝ) ≤ 2*m := hr.trans hr'
      linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK.le hp),mul_nonneg hK.le hm.le]
    have ht := Real.log_le_log h₀ (hv.trans hu)
    rw [Real.log_mul (by positivity) (by positivity)] at ht
    have hj := Real.log_le_sub_one_of_pos (show 0 < 1+D.high/(a+1) by positivity)
    have hj' := Real.log_le_sub_one_of_pos (show 0 < 8*k*(a+1) by positivity)
    have ha' : a*(D.high/(a+1)) ≤ D.high := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
    linarith only [mul_le_mul_of_nonneg_left (ht.trans (add_le_add hj' hj)) ha,ha',ha,mul_nonneg hK.le ha,hK]
  have hb' : s*n * Real.log x ≤ 8*k*n + s*n*Real.log y + a := by
    by_cases h : n=0
    · simp [h,ha]
    have hN := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero h)
    have hv : x ≤ 8*k*y*(1+a/n) := by
      have h₁ := div_nonneg ha hN.le
      have h₂ : 8 ≤ 8*k*y*(1+a/n) :=
        ((le_mul_of_one_le_right (by norm_num) hk).trans (le_mul_of_one_le_right (by positivity) hy)).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right h₁))
      refine he _ h₂ ?_
      have hu : (n:ℝ) ≤ y*m := (div_le_iff₀ hm).mp (le_max_right _ _)
      have hh : D.high ≤ (1+a/n)*(y*m) := by
        refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity)))
        rw [add_mul,div_mul_cancel₀ _ hN.ne']
        gcongr
      linarith only [mul_le_mul_of_nonneg_left hh hK.le,mul_nonneg hK.le hp]
    have ht := Real.log_le_log h₀ hv
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at ht
    have hj := Real.log_le_sub_one_of_pos (show 0 < 1+a/n by positivity)
    have hj' := Real.log_le_sub_one_of_pos (show 0 < 8*k by positivity)
    have hu : s*n*(a/n)=s*a := by rw [mul_assoc,mul_div_cancel₀ _ hN.ne']
    linarith only [mul_le_mul_of_nonneg_left (ht.trans (add_le_add (add_le_add_left hj' _) hj)) (mul_nonneg hs hn),
      hu,mul_nonneg hs hn,mul_le_mul_of_nonneg_right hs' ha,mul_le_mul_of_nonneg_right hs' (mul_nonneg hK.le hn)]
  change D.high*Real.log x ≤ _ + s*n*Real.log y
  linarith only [mul_le_mul_of_nonneg_right hd (Real.log_nonneg hx),hb,hb']

theorem normalized (hk : 1 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a)
    (hd : D.high ≤ s*n+a) (hz : z ∈ P.region) :
    D.weight k (P.R z)*Real.exp D.size ≤ ‖power D.exp z‖ * D.reserve k a n * growth s n z := by
  have hu := D.growth_high hk hs hs' ha hd hz
  have hr := zero_lt_one.trans_le (P.big hz)
  have ht := norm_pos_iff.mpr (P.nz hz)
  have hp := D.shift_pos k hr
  rw [Real.log_div (by positivity) ht.ne'] at hu
  have hl : Real.log (2/P.R z)+Real.log ‖z‖ ≤ 8 := by
    rw [← Real.log_mul (by positivity) ht.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith [hz.2]
  have hf : Real.log (4*P.R z)-Real.log ‖z‖ ≤ 8 := by
    rw [← Real.log_div (by positivity) ht.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ ht]
    linarith [P.sizeR z]
  have hh := mul_le_mul_of_nonneg_right hk D.size_pos
  simp only [power_norm,reserve,weight,growth,← Real.exp_add,Real.exp_le_exp,heat,exp,size] at hh ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hl D.lpos,mul_le_mul_of_nonneg_left hf D.fpos,
    hh,D.hpos,D.lpos,D.fpos,mul_nonneg (zero_le_one.trans hk) (Nat.cast_nonneg (α:=ℝ) n)]

end Profile
end Hilbert16.Transfer.Sector

