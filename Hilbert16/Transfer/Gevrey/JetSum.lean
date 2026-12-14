module

public import Hilbert16.Transfer.Gevrey.Order
public import Hilbert16.Transfer.Gevrey.GateJets

@[expose] public section

/-! A finite, geometrically shrinking sequence of jet bounds. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {n k m s j : ℕ} {H B C h : ℝ} {V : E → ℝ} {A : ℕ → E → ℂ} {a : ℕ → ℂ}

def jetSum (s : ℕ) (f : E → ℂ) (x : E) := ∑ k ∈ Finset.range (s+1), ‖iteratedFDeriv ℝ k f x‖

lemma jetSum_congr {f g : E → ℂ} (h : f =ᶠ[𝓝 x] g) (s : ℕ) : jetSum s f x = jetSum s g x := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]

lemma jetSum_le {f : E → ℂ} (h : ∀ k ≤ s, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    jetSum s f x ≤ (s+1)*B := by
  have ht := Finset.sum_le_sum (s := Finset.range (s+1)) fun k hk => h k (by have := Finset.mem_range.mp hk; omega)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,jetSum] using ht

lemma major_tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2) :
    ∑ j ∈ Finset.Ico m n, major C h j ≤ 2 * major C h m := by
  have ht (t : ℕ) (ht : m ≤ t) (ht' : t ≤ n) :
      ∑ j ∈ Finset.Ico m t, major C h j ≤ 2*major C h m - 2*major C h t := by
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [Finset.sum_Ico_succ_top ht]
      linarith [shrink hC hh hn (show t < n from ht'),ih (by omega)]
  linarith [ht n hm le_rfl,major_nonneg hC hh n]

lemma jet_tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2) (hB : 0 ≤ B)
    (ha : ∀ j ∈ Finset.Ico m n, ContDiffAt ℝ s (A j) x)
    (hb : ∀ j ∈ Finset.Ico m n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ B*major C h j) :
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, A j z) x ≤ (s+1)*(B*(2*major C h m)) := by
  refine jetSum_le fun k hk => ?_
  rw [iteratedFDeriv_fun_sum_apply (n := k) (fun j hj => (ha j hj).of_le (by exact_mod_cast hk))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => hb j hj k hk)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (major_tail hC hh hm hn) hB

lemma gated_tail (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {a : ℕ → ℂ} {C h H : ℝ} {m n : ℕ},
    0 ≤ C → 0 ≤ h → m ≤ n → h*n ≤ 1/2 → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < n, ContDiffAt ℝ s (A j) x) → (∀ j < n, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*major C h j) →
    (∀ j, ‖a j‖ ≤ 1) →
    jetSum s (fun z => ∑ j ∈ Finset.Ico m n, (gate (V z) j - a j) * A j z) x ≤ B*H^(s+1)*major C h m := by
  obtain ⟨B,hB,hb⟩ := gate_jet s
  let D := ((s:ℝ)+1)*(2^s*B*2)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro E _ _ x V A a C h H m n hC hh hm hn hv hH hr ha hA hq
  have hj := hb hv hH hr
  have hs (j) : ContDiffAt ℝ s (fun z => gate (V z) j - a j) x := (gate_smooth hv j).sub contDiffAt_const
  let R := fun j z => (gate (V z) j - a j)*A j z
  have hw (j : ℕ) (hl : j ∈ Finset.Ico m n) (k) (hk : k ≤ s) :
      ‖iteratedFDeriv ℝ k (R j) x‖ ≤ (2^s*B*H^(s+1))*major C h j := by
    have h' := (Finset.mem_Ico.mp hl).2
    refine (jet_mul (hs j) (ha j h') hk (fun i hi => hj j _ (hq _) i (hi.trans hk))
      (fun i hi => hA j h' i (hi.trans hk))).trans ?_
    have ht := major_nonneg hC hh j
    calc
      _ ≤ 2^s*(B*H^s)*(H*major C h j) := by gcongr; norm_num
      _ = _ := by rw [pow_succ]; ring
  refine (jet_tail hC hh hm hn (by positivity : 0 ≤ 2^s*B*H^(s+1))
    (A := R) (fun j hl => (hs j).mul (ha _ (Finset.mem_Ico.mp hl).2)) hw).trans ?_
  calc
    _ = D*H^(s+1)*major C h m := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (major_nonneg hC hh m)

end Hilbert16.Transfer.Gevrey
