module

public import Hilbert16.Transfer.Gevrey.ExpJets

@[expose] public section

/-! Freezing with a geometric majorant and a translated cutoff. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type*} [NormedAddCommGroup E] {x : E}
  {s j n m : ℕ} {V : E → ℝ} {A : ℕ → E → ℂ} {v K δ X C H : ℝ}


def geom (C : ℝ) (j : ℕ) := C*(3/4:ℝ)^j

lemma geom_nonneg (hC : 0 ≤ C) (j) : 0 ≤ geom C j := by unfold geom; positivity

lemma geom_tail (hC : 0 ≤ C) (hm : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, geom C j ≤ 4 * geom C m := by
  have ht (t : ℕ) (ht : m ≤ t) :
      ∑ j ∈ Finset.Ico m t, geom C j = 4*geom C m - 4*geom C t := by
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [Finset.sum_Ico_succ_top ht,ih]
      unfold geom
      rw [pow_succ]
      ring
  linarith [ht _ hm,geom_nonneg hC n]

lemma geom_exp (hC : 0 ≤ C) (D : Order K δ X) : geom C (lower δ X) ≤ C * Real.exp (-(δ/16)*X) := by
  have he : (3:ℝ)/4 ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4)]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) he _).trans ?_) hC
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith [Real.exp_le_exp.mp D.exp]

lemma major_geom {h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : h*n ≤ 3/4) :
    major C h n ≤ geom C n := by
  have ht : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C*h^n)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hC

section
variable [NormedSpace ℝ E] {B : ℝ}
lemma jet_geom (hC : 0 ≤ C) (hm : m ≤ n) (hB : 0 ≤ B)
    (ha : ∀ j ∈ Finset.Ico m n, ContDiffAt ℝ s (A j) x)
    (hb : ∀ j ∈ Finset.Ico m n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ B*geom C j) :
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, A j z) x ≤ (s+1)*(B*(4*geom C m)) := by
  refine jetSum_le fun k hk => ?_
  rw [iteratedFDeriv_fun_sum_apply (n := k) (fun j hj => (ha j hj).of_le (by exact_mod_cast hk))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => hb j hj k hk)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_tail hC hm) hB

lemma gated_geom (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {a : ℕ → ℂ} {C H : ℝ} {m n : ℕ},
    0 ≤ C → m ≤ n → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < n, ContDiffAt ℝ s (A j) x) → (∀ j < n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*geom C j) →
    (∀ j, ‖a j‖ ≤ 1) →
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, (gate (V z) j - a j) * A j z) x ≤ B*H^(s+1)*geom C m := by
  obtain ⟨B,hB,hb⟩ := gate_jet s
  let D := ((s:ℝ)+1)*(2^s*B*4)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro E _ _ x V A a C H m n hC hm hv hH hr ha hA hq
  have hj := hb hv hH hr
  have hs (j) : ContDiffAt ℝ s (fun z => gate (V z) j - a j) x := (gate_smooth hv j).sub contDiffAt_const
  let R := fun j z => (gate (V z) j - a j)*A j z
  have hw (j : ℕ) (hl : j ∈ Finset.Ico m n) (k) (hk : k ≤ s) :
      ‖iteratedFDeriv ℝ k (R j) x‖ ≤ (2^s*B*H^(s+1))*geom C j := by
    have h' := (Finset.mem_Ico.mp hl).2
    refine (jet_mul (hs j) (ha j h') hk (fun i hi => hj j _ (hq _) i (hi.trans hk))
      (fun i hi => hA j h' i (hi.trans hk))).trans ?_
    have ht := geom_nonneg hC j
    calc
      _ ≤ 2^s*(B*H^s)*(H*geom C j) := by gcongr; norm_num
      _ = _ := by rw [pow_succ]; ring
  refine (jet_geom hC hm (by positivity : 0 ≤ 2^s*B*H^(s+1))
    (A := R) (fun j hl => (hs j).mul (ha _ (Finset.mem_Ico.mp hl).2)) hw).trans ?_
  calc
    _ = D*H^(s+1)*geom C m := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (geom_nonneg hC m)

end

theorem freeze_geom (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {C K δ X H : ℝ},
    Order K δ X → δ*X/2 < V x → V x ≤ δ*X → 0 ≤ C → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < upper δ X, ContDiffAt ℝ s (A j) x) →
    (∀ j < upper δ X, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*geom C j) →
    jetSum s (realize V A) x ≤ B*H^(s+1)*C ∧
    jetSum s (realize V A - freeze (V x) A) x ≤ B*H^(s+1)*C*Real.exp (-(δ/16)*X) := by
  obtain ⟨B,hB,hb⟩ := gated_geom s
  refine ⟨B,hB,?_⟩
  intro E _ _ x V A C K δ X H D he he' hC hv hH hr ha hA
  have hm : (lower δ X : ℝ) < V x := (Nat.floor_le (half_pos (mul_pos D.pos D.size)).le).trans_lt he
  have hn := he'.trans_lt D.right
  have hmn : lower δ X ≤ upper δ X := Nat.cast_le.mp (hm.trans hn).le
  constructor
  · rw [jetSum_congr (realize_eq hv.continuousAt hn)]
    have hh := hb (a := fun _ => 0) hC (Nat.zero_le _) hv hH hr ha hA (by simp)
    simpa only [Nat.Ico_zero_eq_range,sub_zero,geom,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using hh
  rw [jetSum_congr (freeze_error hv.continuousAt hm hn)]
  have hh := hb hC hmn hv hH hr ha hA (gate_bound (V x))
  refine hh.trans ?_
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (geom_exp hC D) (by positivity)

end Hilbert16.Transfer.Gevrey
