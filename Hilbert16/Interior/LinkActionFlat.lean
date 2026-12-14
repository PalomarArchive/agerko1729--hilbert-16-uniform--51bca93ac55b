module

public import Hilbert16.Interior.LinkActionOrbit

@[expose] public section

/-! # Bounded corners of additive transfers at vanishing relative span -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ} {δ L : ℝ}

theorem flat_region (hδ : |δ| < 1/2) : Region (0,δ) := ⟨le_rfl,hδ⟩

theorem flat_turn (hδ : |δ| < 1/2) (t : ℝ) : turn (0,δ) t = 0 :=
  Additive.agrees (flat_region hδ).allowed Additive.zero_mem (by simp [Additive.advance])

theorem flat_values (E : Profile n) (up : Bool) (β a : Amplitudes n) (hδ : |δ| < 1/2) (t : ℝ) :
    values E up β a (0,δ) t = a := by ext; simp [values,power,flat_turn hδ,height]

variable {E : Profile n} {S : Profile m} {β : Amplitudes n} {up : Bool}
    {f : KernelArg Q n → ℝ} {K : Set Q} {p : Q} {r : ℝ} {a : Amplitudes n} {z : ℝ}

theorem flatG (G : Envelope f K r r E) (hδ : |δ| < 1/2) (hL : 0 ≤ L)
    (hp : p ∈ K) (ha : ‖a‖ ≤ r) (hz : |z| ≤ r) : ((((p,a,(0,δ)),L),z) : Target Q n) ∈ valid (root E up f) := by
  let s := fun t => z*Real.exp (-L*t)
  refine ⟨s,by simp [s],fun t ht => ?_⟩
  have he : |s t| ≤ r := by
    rw [show |s t| = |z| *Real.exp (-L*t) by rw [abs_mul,abs_of_pos (Real.exp_pos _)]]
    exact (mul_le_of_le_one_right (abs_nonneg z) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) ht.1))).trans hz
  have hu b (hb : ‖b‖ ≤ r) := G.analytic (p,b,s t) ⟨hp,mem_closedBall_zero_iff.mpr hb,abs_le.mp he⟩
  refine ⟨?_,analytic_root E up (flat_region hδ) ht (by rw [flat_values _ _ _ _ hδ]; exact hu _ ha)
    (hu _ (by simpa using G.radius.le))⟩
  refine (((hasDerivAt_id' t).const_mul (-L)).exp.const_mul z).congr_deriv ?_
  simp only [root,perturb,rateG,Additive.slope,neg_zero,ite_self,zero_div,zero_mul,add_zero,s]
  ring

theorem flatH {F : KernelArg (Q × Amplitudes m) n → ℝ} (G : Envelope F (Additive.Annulus.range K r) r r E)
    {b : Amplitudes m} (hδ : |δ| < 1/2) (hL : 0 ≤ L)
    (hp : p ∈ K) (hb : ‖b‖ ≤ r) (ha : ‖a‖ ≤ G.cap) (hz : |z| ≤ G.cap) :
    (((((p,b),a,(0,δ)),L),z) : Target (Q × Amplitudes m) n) ∈ valid (layers S E β F) := by
  have hi : (p,b) ∈ Additive.Annulus.range K r := ⟨hp,mem_closedBall_zero_iff.mpr hb⟩
  have h₂ : 0 ≤ 2*L := mul_nonneg zero_le_two hL
  have hl (t : ℝ) (ht : t ∈ Time) : ‖(four E).val a L t‖ ≤ G.size (2*L) t := by
    refine G.controls fun i => ?_
    have hs := (side_time (E.endAt i) ht).1
    have he : Interior.layer (E.endAt i) (4*E.r i) L t ≤ Interior.layer (E.endAt i) (E.r i) (2*L) t := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hs)
      linarith [mul_nonneg (E.positive i).le hL]
    rw [Profile.val,abs_mul,abs_of_pos (layer_positive ..)]
    exact mul_le_mul ((norm_le_pi_norm a i).trans ha) he (layer_positive ..).le G.pos.le
  have hk (t : ℝ) : |L*rateH (0,δ) t| ≤ 2*L := by
    have hh : 0 < 1+δ := by linarith [(abs_lt.mp hδ).1]
    have hc : 1/(1+δ) ≤ 2 := (div_le_iff₀ hh).mpr (by linarith [(abs_lt.mp hδ).1])
    simp only [rateH,clockRate,stretch,flat_turn hδ,Real.exp_zero,abs_mul,abs_of_nonneg hL,
      abs_of_pos (one_div_pos.mpr hh)]
    linarith [mul_le_mul_of_nonneg_left hc hL]
  refine (G.solve h₂ hz (fun u hu => ?_) (fun t ht v hv => ?_)).1
  · have he : ‖(four E).val a L u.1‖ ≤ r := (hl _ hu.1).trans (G.size_bound h₂ hu.1)
    have hg c (hc : ‖c‖ ≤ r) := G.analytic ((p,b),c,u.2) ⟨hi,mem_closedBall_zero_iff.mpr hc,hu.2⟩
    refine analytic_layers E S β (flat_region hδ) hu.1 ?_ ?_
    · simp only [flat_values _ _ _ _ hδ]; exact hg _ he
    simp only [flat_values _ _ _ _ hδ]; exact hg 0 (by simpa using G.radius.le)
  refine ⟨_,hi,_,hl t ht,0,le_rfl,?_⟩
  simp only [layers,flat_values _ _ _ _ hδ,zero_mul,add_zero]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hk t) (abs_nonneg _)

end Hilbert16.Interior.Links.Action

