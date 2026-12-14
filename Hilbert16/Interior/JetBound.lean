module

public import Hilbert16.Interior.ScalarJet

@[expose] public section

/-!
# Uniform finite jet bounds on pole-free rational fields (Lemma 12.11)

Both estimates hold on any compact complex state set,
pointwise wherever the denominator has the stated margin.
This includes normalized complex coefficient families.
-/

namespace Hilbert16.Interior.Scalar

open Set Filter
open scoped Topology

noncomputable section

variable {m q : ℕ}

abbrev Params (m q : ℕ) := Coeff m × Coeff q

def num (w : Params m q × ℂ) := poly w.1.1 w.2
def den (w : Params m q × ℂ) := poly w.1.2 w.2
def rat (w : Params m q × ℂ) := num w/den w

theorem analytic_num (w : Params m q × ℂ) : AnalyticAt ℂ num w :=
  (analytic_poly _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)

theorem analytic_den (w : Params m q × ℂ) : AnalyticAt ℂ den w :=
  (analytic_poly _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)

theorem analytic_rat {w : Params m q × ℂ} (h : den w ≠ 0) : AnalyticAt ℂ rat w :=
  (analytic_num w).div (analytic_den w) h

theorem rational_jet {a : Coeff m} {b : Coeff q} {z : ℂ} (h : a ≠ 0) (hn : poly b z ≠ 0) :
    0 < size m rat ((a,b),z) := by
  obtain ⟨j,hj,hk⟩ := high h z
  have he : ∃ i ≤ m, jet rat i ((a,b),z) ≠ 0 := by
    by_contra! h₀
    let f := fun u => poly a u/poly b u
    have hf : AnalyticAt ℂ f z := (at_poly _ _).div (at_poly _ _) hn
    have hm : poly a =ᶠ[𝓝 z] f * poly b := by
      filter_upwards [(at_poly b z).continuousAt.eventually_ne hn] with u hu
      exact (div_mul_cancel₀ _ hu).symm
    apply hk
    rw [hm.iteratedDeriv_eq j,iteratedDeriv_mul hf.contDiffAt (at_poly b z).contDiffAt]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h' : iteratedDeriv i f z = 0 := h₀ i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
    simp [h']
  obtain ⟨i,hi,he⟩ := he
  exact size_pos hi he

theorem scaling (u : ℂ) (a : Coeff m) (b : Coeff q) (z : ℂ) :
    rat ((u • a,b),z) = u*rat ((a,b),z) := by
  simp [rat,num,den,poly,mul_assoc,← Finset.mul_sum,mul_div_assoc]

theorem size_scaling (u : ℂ) (a : Coeff m) (b : Coeff q) (z : ℂ) :
    size m rat ((u • a,b),z) = ‖u‖*size m rat ((a,b),z) := by
  unfold size
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [jet,scaling,iteratedDeriv_const_mul_field,norm_mul]

def compactSet (m q : ℕ) (K : Set ℂ) (D δ : ℝ) : Set (Params m q × ℂ) :=
  ((Metric.sphere 0 1 ×ˢ Metric.closedBall 0 D) ×ˢ K) ∩ {w | δ ≤ ‖den w‖}

theorem compact {K : Set ℂ} (h : IsCompact K) (D δ : ℝ) : IsCompact (compactSet m q K D δ) :=
  (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod h).inter_right
    (isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun x => (analytic_den x).continuousAt.norm))

theorem normalized (m q : ℕ) {K : Set ℂ} (h : IsCompact K) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ w ∈ compactSet m q K D δ, ‖rat w‖ ≤ C ∧ c ≤ size m rat w := by
  let S := compactSet m q K D δ
  have hc : IsCompact S := compact h D δ
  have hn (w) (hw : w ∈ S) : den w ≠ 0 := norm_pos_iff.mp (hδ.trans_le hw.2)
  have ha : AnalyticOnNhd ℂ rat S := fun w hw => analytic_rat (hn w hw)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn hs (size_continuous (m := m) ha)
    have hi : ‖w.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp hw.1.1.1
    have h₀ := rational_jet (a := w.1.1) (b := w.1.2) (z := w.2)
      (norm_pos_iff.mp (hi.symm ▸ zero_lt_one)) (hn w hw)
    exact ⟨_,h₀,max C 1,zero_lt_one.trans_le (le_max_right ..),
      fun v hv => ⟨(hC _ hv).trans (le_max_left ..),hm hv⟩⟩
  exact ⟨1,zero_lt_one,1,zero_lt_one,fun w hw => (hs ⟨w,hw⟩).elim⟩

theorem jet_bounds (m q : ℕ) {K : Set ℂ} (h : IsCompact K) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ (a : Coeff m) (b : Coeff q) (z : ℂ), z ∈ K → ‖b‖ ≤ D →
      δ ≤ ‖poly b z‖ → ‖rat ((a,b),z)‖ ≤ C*‖a‖ ∧ c*‖a‖ ≤ size m rat ((a,b),z) := by
  obtain ⟨c,hc,C,hC,hb⟩ := normalized m q h D hδ
  refine ⟨c,hc,C,hC,fun a b z hz hd he => ?_⟩
  by_cases ha : a = 0
  · subst a
    simp [rat,num,poly]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  let u : ℂ := ‖a‖
  have hp : ‖u‖ = ‖a‖ := by simp [u]
  have hu : u ≠ 0 := norm_pos_iff.mp (hp.symm ▸ norm_pos_iff.mpr ha)
  let p := u⁻¹ • a
  have hp' : ‖p‖ = 1 := by simp [p,norm_smul,hp,ha]
  obtain ⟨h₁,h₂⟩ := hb ((p,b),z)
    ⟨⟨⟨mem_sphere_zero_iff_norm.mpr hp',mem_closedBall_zero_iff.mpr hd⟩,hz⟩,he⟩
  have hi : u • p = a := by simp [p,smul_smul,hu]
  rw [← hp,← hi,scaling,norm_mul,size_scaling]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg u)],
    by linarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg u)]⟩

end
end Hilbert16.Interior.Scalar
