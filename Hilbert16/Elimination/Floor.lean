module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

/-!
# Floors of Definition 8.1

Positive integer powers are cofinal among all real powers at
zero. Using one extra power absorbs any fixed constant.
-/

noncomputable section
open Filter Set Topology Function
namespace Hilbert16.Elimination

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E]

structure Floor (l : Filter ι) where
  r : ι → ℝ
  pos : ∀ᶠ i in l, 0 < r i
  zero : Tendsto r l (𝓝 0)

namespace Floor
variable (D : Floor l) {f : ι → E}

theorem valid : ∀ᶠ i in l, 0 < D.r i ∧ D.r i ≤ 1 :=
  D.pos.and (D.zero.eventually (eventually_le_nhds zero_lt_one))

def Visible (f : ι → E) : Prop :=
  ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * D.r i ^ n ≤ ‖f i‖

def Negligible (f : ι → E) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in l, ‖f i‖ ≤ D.r i ^ n

def Moderate (f : ι → E) : Prop :=
  ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ‖f i‖ * D.r i ^ n ≤ C

variable {D}

theorem Negligible.littleO (h : D.Negligible f) (N : ℝ) :
    Asymptotics.IsLittleO l f (fun i => D.r i ^ N) := by
  obtain ⟨n,hn⟩ := exists_nat_gt N
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [D.valid,h (n+1),D.zero.eventually (eventually_le_nhds hc)] with i hi h₁ h₂
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hi.1 _)]
  rw [pow_succ'] at h₁
  refine h₁.trans (mul_le_mul h₂ ?_ (pow_nonneg hi.1.le _) hc.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le

theorem negligible_iff : D.Negligible f ↔
    ∀ N : ℝ, 0 < N → Asymptotics.IsLittleO l f (fun i => D.r i ^ N) := by
  refine ⟨fun h n _ => h.littleO n,fun h n => ?_⟩
  have h₁ := (h ((n+1:ℕ):ℝ) (by positivity)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h₁,D.valid] with i h₁ hi
  rw [one_mul,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hi.1.le _)] at h₁
  exact h₁.trans (pow_le_pow_of_le_one hi.1.le hi.2 (by omega))

theorem visible_iff : D.Visible f ↔ ∃ c N : ℝ, 0 < c ∧ 0 < N ∧ ∀ᶠ i in l, c * D.r i ^ N ≤ ‖f i‖ := by
  constructor
  · rintro ⟨n,c,hc,h⟩
    refine ⟨c,(n+1:ℕ),hc,by positivity,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.1.le hi.2 (by omega)) hc.le).trans hv
  · rintro ⟨c,N,hc,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt N
    refine ⟨n,c,hc,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [← Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le) hc.le).trans hv

theorem moderate_iff : D.Moderate f ↔ ∃ c N : ℝ, 0 < c ∧ 0 < N ∧ ∀ᶠ i in l, ‖f i‖ ≤ c * D.r i ^ (-N) := by
  constructor
  · rintro ⟨n,c,hc,h⟩
    refine ⟨c,(n+1:ℕ),hc,by positivity,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_neg hi.1.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (pow_pos hi.1 _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.1.le hi.2 (by omega)) (norm_nonneg _)).trans hv
  · rintro ⟨c,N,hc,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt N
    refine ⟨n,c,hc,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_neg hi.1.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hi.1 _)] at hv
    rw [← Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le)
      (norm_nonneg _)).trans hv

theorem Visible.not_negligible [l.NeBot] (h : D.Visible f) : ¬D.Negligible f := by
  rintro hn
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (D.pos.and (h.and ((hn (n+1)).and
    (D.zero.eventually (eventually_lt_nhds hc))))).exists
  rw [pow_succ'] at h₃
  exact (mul_lt_mul_of_pos_right h₄ (pow_pos h₁ n)).not_ge (h₂.trans h₃)

def pull {κ : Type*} {k : Filter κ} (D : Floor l) {s : κ → ι} (hs : Tendsto s k l) : Floor k :=
  ⟨D.r ∘ s,hs.eventually D.pos,D.zero.comp hs⟩

theorem classify (D : Floor (atTop : Filter ℕ)) (f : ℕ → E) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      (D.pull hφ.tendsto_atTop).Visible (f ∘ φ) ∨ (D.pull hφ.tendsto_atTop).Negligible (f ∘ φ) := by
  by_cases h : D.Negligible f
  · exact ⟨id,strictMono_id,Or.inr h⟩
  unfold Negligible at h
  obtain ⟨n,hn⟩ := not_forall.mp h
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  refine ⟨φ,hφ,Or.inl ⟨n,1,one_pos,Eventually.of_forall fun i => ?_⟩⟩
  rw [one_mul]
  exact (lt_of_not_ge (h i)).le

end Floor
end Hilbert16.Elimination
