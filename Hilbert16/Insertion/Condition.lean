module

public import Hilbert16.Insertion.Kernel

@[expose] public section

/-! Full linear recovery estimates from the extra-direction estimate. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Flags Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)

theorem slopes {ι : Type} [Finite ι] (u : ι → Space T.E.f →L[ℝ] ℝ) (h : ∀ i, T.slope (u i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 → ∀ i, ‖u i v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ := by
  choose c _ hc using h
  obtain ⟨K,hK⟩ := (Set.finite_range c).bddAbove
  refine ⟨max K 0,le_max_right _ _,fun q hq v hv i => ?_⟩
  have hu := hc i q hq v hv
  rw [(u i).fderiv] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right ((hK (mem_range_self i)).trans (le_max_left _ _)) (norm_nonneg _))

theorem kernel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 →
    ‖v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ := by
  have hx (i : ↥T.E.f.free) : T.slope (freeCoord T.E.f i) :=
    T.slope_node (Finset.mem_union_left _ (Finset.mem_sdiff.mp i.2).1) ⟨(freeCoord _ _).analyticAt,fun _ _ => rfl⟩
  have hy (i : ↥T.E.f.ordinary) : T.slope (ordinary T.E.f i) :=
    T.slope_node (Finset.mem_union_right _ i.2) ⟨(ordinary _ _).analyticAt,fun _ _ => rfl⟩
  obtain ⟨a,ha,hx⟩ := T.slopes _ hx
  obtain ⟨b,hb,hy⟩ := T.slopes _ hy
  refine ⟨max a b,ha.trans (le_max_left _ _),fun q hq v hv => ?_⟩
  have hu : ‖v.1‖ ≤ a * ‖fderiv ℝ T.logWidth q v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hx _ hq v hv)
  have hh : ‖v.2‖ ≤ b * ‖fderiv ℝ T.logWidth q v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr (hy _ hq v hv)
  rw [Prod.norm_def]
  exact max_le (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem old_section : ∃ J : Space D.f →L[ℝ] Space T.E.f, RightInverse J T.old := by
  obtain ⟨i,hi⟩ := T.regular.exists
  let p := T.E.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.back p).toLinearMap hi).toContinuousLinearEquiv
  have he : fderiv ℝ T.back p = T.old.prod (fderiv ℝ T.logWidth p) :=
    (T.old.hasFDerivAt.prodMk ((T.add.log_spec T.E.M.valid).1 p).differentiableAt.hasFDerivAt).fderiv
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _),fun v => ?_⟩
  have hu : fderiv ℝ T.back p (e.symm (v,0)) = (v,0) := e.apply_symm_apply _
  rw [he] at hu
  exact congrArg Prod.fst hu

theorem full_bound : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ q ∈ T.high, ∀ v,
    ‖v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖ + (C * ‖fderiv ℝ T.logWidth q‖ + 1) * K * ‖T.old v‖ := by
  obtain ⟨C,hC,hb⟩ := T.kernel_bound
  obtain ⟨J,hJ⟩ := T.old_section
  refine ⟨C,‖J‖,hC,norm_nonneg _,fun q hq v => ?_⟩
  let z := J (T.old v)
  let A := fderiv ℝ T.logWidth q
  have he : T.old (v-z) = 0 := by rw [map_sub,show T.old z = _ from hJ _,sub_self]
  have hu : ‖A (v-z)‖ ≤ ‖A v‖ + ‖A‖*‖z‖ := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right (A.le_opNorm z) _)
  calc
    ‖v‖ ≤ ‖v-z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (v-z) z
    _ ≤ C * (‖A v‖ + ‖A‖ * ‖z‖) + ‖z‖ :=
      add_le_add_left ((hb _ hq _ he).trans (mul_le_mul_of_nonneg_left hu hC)) _
    _ = C * ‖A v‖ + (C * ‖A‖ + 1) * ‖z‖ := by ring
    _ ≤ C * ‖A v‖ + (C * ‖A‖ + 1) * (‖J‖ * ‖T.old v‖) := by gcongr; exact J.le_opNorm _
    _ = _ := by rw [mul_assoc]

end Hilbert16.Insertion.Extension
