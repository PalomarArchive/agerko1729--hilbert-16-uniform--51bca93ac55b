module

public import Hilbert16.Interior.LinkSlope

@[expose] public section

/-! # A convergent multiplicative relation forces an exact relation between logarithmic coefficients -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
    (L : Layout f l n) {b : ℝ} {i j k : Fin (n+1)}

theorem independent_limits (a : Fin (n+1) → ℝ)
    (h : Tendsto (∑ i, a i • L.scale i) l (𝓝 b)) : a = 0 := by
  classical
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  by_cases hs : S.Nonempty
  swap
  · ext i
    by_contra he
    exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  let k := S.max' hs
  have hk := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hp := L.grows k
  have ht (i) (_ : i ∈ Finset.univ) :
      Tendsto (fun x => a i*L.scale i x / L.scale k x) l (𝓝 (if i=k then a k else 0)) := by
    by_cases he : i = k
    · subst i
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      exact (hp.eventually_gt_atTop 0).mono fun _ h => (mul_div_cancel_right₀ _ h.ne').symm
    rw [ite_eq_right he]
    by_cases hh : a i = 0
    · simp [hh]
    have ha : i < k := lt_of_le_of_ne (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) he
    simpa only [mul_zero,mul_div_assoc] using ((L.order i k).mp ha).tendsto_div_nhds_zero.const_mul (a i)
  have ha := tendsto_finsetSum _ ht
  have hh := h.mul (tendsto_inv_atTop_zero.comp hp)
  simp only [mul_zero,comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← div_eq_mul_inv,Finset.sum_div] at hh
  have he := tendsto_nhds_unique ha hh
  simp at he
  exact (hk he).elim

theorem coeff_mul (hi : L.dep i) (hj : L.dep j) (hk : L.dep k) (hb : 0 < b)
    (h : Tendsto (L.scale j * L.scale k / L.scale i) l (𝓝 b)) :
    L.coeff i - L.coeff j = L.coeff k := by
  have ht : Tendsto (L.anchorLog j + L.anchorLog k - L.anchorLog i) l (𝓝 (Real.log b)) := by
    refine (h.log hb.ne').congr' ?_
    filter_upwards [(L.grows i).eventually_gt_atTop 0,(L.grows j).eventually_gt_atTop 0,
      (L.grows k).eventually_gt_atTop 0] with x hi hj hk
    change Real.log (L.scale j x * L.scale k x / L.scale i x) = _
    rw [Real.log_div (mul_ne_zero hj.ne' hk.ne') hi.ne',Real.log_mul hj.ne' hk.ne']
    rfl
  obtain ⟨a,ha⟩ := L.background_converges i
  obtain ⟨b,hb⟩ := L.background_converges j
  obtain ⟨c,hc⟩ := L.background_converges k
  have he : L.background j + L.background k - L.background i - (L.anchorLog j + L.anchorLog k - L.anchorLog i) =
      ∑ u, (L.coeff i - L.coeff j - L.coeff k) u • L.scale u := by
    simp only [L.relation hi,L.relation hj,L.relation hk,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
    abel
  have hs := ((hb.add hc).sub ha).sub ht
  exact sub_eq_zero.mp (L.independent_limits _ (hs.congr' (.of_eq he)))

end Hilbert16.Flags.Layout

