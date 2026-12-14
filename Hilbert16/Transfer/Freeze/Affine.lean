module

public import Hilbert16.Transfer.Freeze.Change
public import Hilbert16.Transfer.Charges
public import Hilbert16.Flags.Freezing.Apply

@[expose] public section

/-! Lower-coordinate representatives of dependent logarithms, with
uniform estimates on the balls around balanced points. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {z : Point n Y}

def affineValue (c : Fin (n+1) → ℝ) (g : Y → ℂ) (z : Point n Y) := (∑ j,(c j:ℂ)*z.1 j) + g z.2

def depLog (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) := affineValue (L.coeff j) (bg j)
def depScale (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) (z : Point n Y) :=
  Complex.exp (L.depLog bg j z)

lemma affine_lower (hc : ∀ j,c j ≠ 0 → j ≤ i) (z : Point n Y) :
    affineValue c g (lowerPoint i z) = affineValue c g z := by
  refine congrArg (fun w => w + g z.2) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : c j = 0
  · simp [h]
  rw [show (lowerPoint i z).1 j = z.1 j from ite_eq_left (hc j h)]

lemma Balanced.depScale (h : L.Balanced bg z) (hd : L.dep j) (hi : L.child j ≤ i) :
    L.depScale bg j (lowerPoint i z) = z.1 j := by
  rw [Layout.depScale,depLog,affine_lower (fun _ h => (L.coeff_le_child h).trans hi)]
  exact (h _ hd).symm

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma affine_analytic (hg : AnalyticAt ℂ g z.2) : AnalyticAt ℂ (affineValue c g) z := by
  refine (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_).add (hg.comp_of_eq analyticAt_snd rfl)
  exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst

namespace Moving
variable [m.NeBot] (h : T.Inputs bg J K ord) (i : Fin (n+1)) (e : ℝ)
include h

lemma Inputs.halo_balanced : ∀ᶠ v in T.halo ord i e,L.Balanced bg (T.point ord v.1) :=
  (T.halo_proj ord i e).eventually (h.active_balanced i e)

lemma Inputs.ord_change (hg : AnalyticOnNhd ℂ g J) :
    Change (T.halo ord i e) (fun v => T.re i v.1) (fun v => g v.2.2) (fun v => g (ord v.1)) := by
  have ha := Change.of_dist (T.halo_large ord i e) (T.halo_ord ord i e)
  intro s hs
  exact h.band.halo_compact i e fun u hu y hy ho ht =>
    ((ha.mono hu).analytic ht ho (hg y (h.subset hy))).eventually hs

lemma Inputs.halo_ord_bound (hg : AnalyticOnNhd ℂ g J) :
    ∃ C,∀ᶠ v in T.halo ord i e,AnalyticAt ℂ g v.2.2 ∧ ‖g v.2.2‖ ≤ C := by
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset).norm).bddAbove
  refine ⟨C+1,h.band.halo_compact i e fun u _ y hy _ ht => ?_⟩
  have ha := hg y (h.subset hy)
  exact (ht.eventually ha.eventually_analyticAt).and
    ((ha.continuousAt.norm.tendsto.comp ht).eventually (eventually_le_nhds ((hC (mem_image_of_mem _ hy)).trans_lt (lt_add_one C))))

lemma Inputs.affine_change (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) :
    Change (T.halo ord i e) (fun v => T.re i v.1)
      (fun v => affineValue c g v.2) (fun v => affineValue c g (T.point ord v.1)) := by
  let D := ∑ j, |c j|
  have hs := Change.of_dist (T.halo_large ord i e) (T.halo_mem ord i e)
  have hh : Change (T.halo ord i e) (fun v => T.re i v.1)
      (fun v => ∑ j,(c j:ℂ)*v.2.1 j) (fun v => T.layer c Finset.univ v.1) := by
    refine hs.dominate (C := D) (.of_forall fun v => ?_)
    rw [dist_eq_norm,layer,← Finset.sum_sub_distrib,show D = ∑ j,|c j| from rfl,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases hj : c j = 0
    · simp [hj]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have he : (lowerPoint i (T.point ord v.1)).1 j = T.Z j v.1 := ite_eq_left (hc j hj)
    rw [← he]
    exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)
  exact hh.add (h.ord_change i e hg)

lemma Inputs.halo_affine (hA : 0 < A) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) :
    ∃ C ≥ (0:ℝ),∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (affineValue c g) v.2 ∧
      |(affineValue c g v.2).re| ≤ C*(1+T.re i v.1) := by
  obtain ⟨D,hD,hd⟩ := T.layer_linear c hA (S := Finset.univ) (fun j _ => hc j) 0
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn (hg.continuousOn.mono h.subset).norm).bddAbove
  obtain ⟨_,ha⟩ := h.halo_ord_bound i e hg
  have hr := T.halo_large ord i e
  have hh := ((h.affine_change i e hc hg).gap hr).norm
  rw [norm_zero] at hh
  refine ⟨D+|C|+1,by positivity,?_⟩
  filter_upwards [ha,hr.eventually_ge_atTop 0,(T.halo_zone ord i e).eventually hd,
    (T.halo_zone ord i e).eventually (h.band.higher (Fin.zero_le _)).mem,
    hh.eventually (eventually_le_nhds one_pos)] with v ha hr hd hv hh
  have ht : |(affineValue c g (T.point ord v.1)).re| ≤ D*T.re i v.1 + |C| :=
    (abs_add_le _ _).trans (add_le_add hd ((Complex.abs_re_le_norm _).trans ((hC (mem_image_of_mem _ hv)).trans (le_abs_self _))))
  have he := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at he
  exact ⟨affine_analytic ha.1,by linarith [abs_sub_abs_le_abs_sub (affineValue c g v.2).re (affineValue c g (T.point ord v.1)).re,
    (mul_nonneg (abs_nonneg C) hr)]⟩

lemma Inputs.scale_ratio (hd : L.dep j) (hc : L.child j ≤ i) (hg : AnalyticOnNhd ℂ (bg j) J) :
    Tendsto (fun v => L.depScale bg j v.2 / T.Z j v.1) (T.halo ord i e) (𝓝 1) := by
  have hr := T.halo_large ord i e
  have hh := (h.affine_change i e (fun _ h => (L.coeff_le_child h).trans hc) hg).exp_ratio hr
  refine (hh.left hr tendsto_const_nhds).congr' ?_
  filter_upwards [h.halo_balanced i e] with v hv
  exact congrArg (fun w => L.depScale bg j v.2/w) (hv j hd).symm

end Moving
end Hilbert16.Flags.Layout
