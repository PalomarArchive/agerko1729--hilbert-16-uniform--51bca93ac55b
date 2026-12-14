module

public import Hilbert16.Transfer.Slow.Solution
public import Hilbert16.Transfer.One.Extraction
public import Hilbert16.Defects.Bounds

@[expose] public section

/-! Optimal truncation along the complex rate domain. -/

noncomputable section
namespace Hilbert16.Transfer
open Set Filter Topology
variable {X : Type*} {l : Filter X} {Q : X → ℂ}

lemma One.Domain.real (h : One.Domain l Q) : Tendsto (fun x => (Q x).re) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.cone.eventually_ge_atTop (max 0 b),h.large.eventually_ge_atTop (Real.exp 1)] with x hx hv
  have ht : 1 ≤ Real.log (2+‖Q x‖) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  exact (le_max_right _ _).trans ((le_mul_of_one_le_right (le_max_left _ _) ht).trans
    ((le_div_iff₀ (by linarith)).mp hx))

namespace Slow

lemma scale_optimal {C a t : ℝ} (hc : 0 < C) (ha : 0 < a) (hs : a ≤ 1/(4*C)) (ht : 4*C ≤ t) :
    C*((⌊a*t⌋₊:ℝ)+1)*t⁻¹ ≤ 1/2 := by
  have ht' : 0 < t := by linarith
  have hf := Nat.floor_le (mul_pos ha ht').le
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hs
  rw [← div_eq_mul_inv,div_le_iff₀ ht']
  nlinarith only [mul_le_mul_of_nonneg_left hf hc.le,mul_le_mul_of_nonneg_right h₁ ht'.le,ht]

lemma half_optimal (a t : ℝ) : (1/2:ℝ)^(⌊a*t⌋₊+1) ≤ Real.exp (-a/2*t) := by
  have hp : (1:ℝ)/2 ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine (pow_le_pow_left₀ (by norm_num) hp _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith [Nat.lt_floor_add_one (a*t)]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Family

variable {J : Set Y} (F : Family J) {y : Y} {z w : ℂ}

def columns : One.Columns Y := fun k v m y => if v = 0 then F.coeff k m y else 0

def cutoff {ρ : ℝ} (hρ : 0 < ρ) : One.Cutoff ρ := One.Cutoff.choose hρ F.pref F.base
  (mul_nonneg F.nonneg (Real.exp_pos _).le) (mul_nonneg F.pos.le (Real.exp_pos _).le)

lemma columns_hol (k v m : ℕ) : AnalyticOnNhd ℂ (F.columns k v m) J := by
  unfold columns
  split_ifs
  · exact fun _ h => F.coeff_hol h _ _
  exact fun _ _ => analyticAt_const

lemma columns_bound {ρ : ℝ} (hρ : 0 < ρ) (k v m : ℕ) (hy : y ∈ J) :
    ‖F.columns k v m y‖ ≤ Gevrey.major (F.cutoff hρ).C (F.cutoff hρ).K m := by
  unfold columns
  split_ifs
  · exact F.coeff_bound hy _ _
  rw [norm_zero]
  exact Gevrey.major_nonneg (F.cutoff hρ).prefactor (F.cutoff hρ).base m

theorem frozen (Q : X → ℂ) (u : X → Y) (K : ℕ) (a : ℝ) (x : X) :
    One.rows 1 Q (One.frozen a Q (fun v i k x => F.columns v i k (u x))) K x =
      F.sum ⌊a*‖Q x‖⌋₊ K (u x) (Complex.exp (-Q x)) (Q x)⁻¹ := by
  rw [F.sum_eq]
  simp only [One.rows,One.row,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul_one,Expansion.weight]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul,mul_neg]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [One.frozen,One.Cutoff.frozen,One.Cutoff.term,columns,Gevrey.sum,div_eq_mul_inv,inv_pow]
  · intro i _ hi
    simp [One.frozen,One.Cutoff.frozen,One.Cutoff.term,columns,Gevrey.sum,hi]
  simp

end Family

namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}

variable [CompleteSpace Y] {u : X → Y}

omit [CompleteSpace Y] in
lemma far_eventually (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J) :
    ∀ᶠ x in l, (Q x,u x) ∈ D.domain := (h.real.eventually_gt_atTop D.far).and hu

theorem approximates (h : One.Domain l Q) (hu : ∀ᶠ x in l, u x ∈ J) :
    One.Approximates l 1 Q (fun v i k x => D.family.columns v i k (u x)) (fun x => D.endpt (Q x,u x)) := by
  intro K
  have hp := D.pos
  have hr := D.rpos
  refine ⟨0,?_⟩
  filter_upwards [(eventually_lt_nhds (by positivity : 0 < 1/(4*D.C))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha ha'
  change 0 < a at ha'
  have hc : 0 < a/4 := by positivity
  refine ⟨8*D.L.radius,a/4,hc,?_⟩
  filter_upwards [D.far_eventually h hu,h.large.eventually_ge_atTop (4*D.C),
    h.large.eventually (Defects.poly_exp 1 1 hc)] with x hx hi he
  simp only [one_mul,pow_one] at he
  simp only [Pi.sub_apply,pow_zero,mul_one,one_mul,D.family.frozen]
  have hw : D.family.scale ⌊a*‖Q x‖⌋₊ * ‖(Q x)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv]
    exact scale_optimal hp ha' ha.le hi
  have hv := mul_le_mul he (half_optimal a ‖Q x‖) (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show a/4*‖Q x‖ + -a/2*‖Q x‖ = -(a/4)*‖Q x‖ by ring] at hv
  refine (D.estimate hx hw K).trans ?_
  rw [mul_add,add_comm (8*D.L.radius*Real.exp (-((K:ℝ)+1)*(Q x).re)),mul_assoc (8*D.L.radius)]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) (by gcongr; norm_num)

end Data
end Slow
end Hilbert16.Transfer

