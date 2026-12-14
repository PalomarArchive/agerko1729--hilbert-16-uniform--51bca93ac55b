module

public import Hilbert16.Transfer.One.Certified

@[expose] public section

/-! The constant column controls the entire buffered endpoint domain. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.One
variable {X : Type*} {l : Filter X} {Q : X → ℂ} {γ ρ : ℝ}

theorem Domain.power_exp_zero (h : Domain l Q) (hγ : 0 < γ) (N : ℕ) :
    Tendsto (fun x => (1+‖Q x‖)^N * Real.exp (-γ*(Q x).re)) l (𝓝 0) := by
  have hz : Tendsto (fun x => (2+‖Q x‖)⁻¹) l (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ h.large)
    exact Eventually.of_forall fun x => by linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hz
  filter_upwards [h.cone.eventually_ge_atTop (((N:ℝ)+1)/γ)] with x hx
  let v := 2+‖Q x‖
  have hp : 1 < v := by unfold v; linarith [norm_nonneg (Q x)]
  have ht : ((N:ℝ)+1)*Real.log v ≤ (Q x).re * γ :=
    (div_le_div_iff₀ hγ (Real.log_pos hp)).mp hx
  have he : Real.exp (Real.log v) = v := Real.exp_log (zero_lt_one.trans hp)
  calc
    _ ≤ v^N * Real.exp (-γ*(Q x).re) := by gcongr; unfold v; linarith
    _ = Real.exp ((N:ℝ)*Real.log v-γ*(Q x).re) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,he,neg_mul]
    _ ≤ Real.exp (-Real.log v) := Real.exp_le_exp.mpr (by linarith only [ht])
    _ = _ := by rw [Real.exp_neg,he]

lemma Cutoff.frozen_zero (P : Cutoff ρ) {g : ℕ → X → ℂ} (hg : P.Bounds l g)
    (hq : Tendsto (fun x => ‖Q x‖) l atTop) {a : ℝ} (ha : 0 < a) (hs : P.K*a ≤ 1/4) :
    Tendsto (Cutoff.frozen a Q g - g 0) l (𝓝 0) := by
  have hz : Tendsto (fun x => 2*P.C*P.K*‖Q x‖⁻¹) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hq).const_mul (2*P.C*P.K)
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hg,(hq.const_mul_atTop ha).eventually_ge_atTop 8] with x hg hx
  have H : Gevrey.Order P.K a ‖Q x‖ := ⟨ha,P.base,hs,hx⟩
  have ht (j) : ‖Cutoff.term Q g j x‖ ≤ Gevrey.major P.C (P.K/‖Q x‖) j := by
    simpa only [Cutoff.term,div_one] using
      Gevrey.major_div one_pos H.size (hg j) (show 1*‖Q x‖ ≤ ‖Q x‖ by simp)
  have hh := Gevrey.tail (a := fun j => Cutoff.term Q g j x) P.prefactor H.nonneg
    (show 1 ≤ Gevrey.upper a ‖Q x‖ from Nat.succ_le_succ (Nat.zero_le _)) H.ratio (fun j _ _ => ht j)
  have he : Gevrey.sum (fun j => Cutoff.term Q g j x) 1 = g 0 x := by simp [Gevrey.sum,Cutoff.term]
  rw [he] at hh
  simpa [Cutoff.frozen,Gevrey.upper,Gevrey.major,div_eq_mul_inv,mul_assoc] using hh

theorem Approximates.zero_column (hγ : 0 < γ) {g : Columns X} {F : X → ℂ}
    (ha : Approximates l γ Q g F) (hq : Domain l Q) {P : Cutoff ρ} (hg : P.Bounds l (g 0 0)) :
    Tendsto (F-g 0 0 0) l (𝓝 0) := by
  obtain ⟨N,hN⟩ := ha 0
  have ht : ∀ᶠ a in 𝓝[>] (0:ℝ), P.K*a ≤ 1/4 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (continuousAt_const.mul continuousAt_id).eventually (eventually_le_nhds (by norm_num))
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ht,B,c,hc,hb⟩ := (hp.and (ht.and hN)).exists
  have he := (Real.tendsto_exp_atBot.comp (hq.large.const_mul_atTop_of_neg (neg_neg_of_pos hc)))
  have hs : Tendsto (fun x => B*((1+‖Q x‖)^N*Real.exp (-γ*(Q x).re)+Real.exp (-c*‖Q x‖))) l (𝓝 0) := by
    simpa using ((hq.power_exp_zero hγ N).add he).const_mul B
  have hv : rows γ Q (frozen a Q g) 0 = Cutoff.frozen a Q (g 0 0) := by
    ext x
    simp [rows,row,frozen,Expansion.weight]
  have hs' : Tendsto (F-Cutoff.frozen a Q (g 0 0)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    simpa only [hv,Nat.cast_zero,zero_add,one_mul] using hb
  have hh := hs'.add (P.frozen_zero hg hq.large ha ht)
  simp only [Pi.sub_apply,sub_add_sub_cancel,zero_add] at hh
  exact hh

end Hilbert16.Transfer.One
