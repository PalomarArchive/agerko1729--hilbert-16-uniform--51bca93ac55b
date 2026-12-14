module

public import Hilbert16.Interior.SectorBand
public import Hilbert16.Transfer.Freeze.Affine

@[expose] public section

/-! The branch at an active point extends to a full ball of ambient
coordinates even if the ball crosses the branch cut. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Canvas
open Transfer AnalyticSeries Sector Moving
variable {α β Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i r t : Fin (n+1)} {A B U p M b s : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {J' : Set Z} {g : Y → Z}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

lemma ordinary_halo [CompleteSpace Z] (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J') (ho : IsOpen J')
    (h : T.Inputs bg J K ord) (i : Fin (n+1)) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ g v.2.2 ∧ g v.2.2 ∈ J' :=
  h.band.halo_compact i e fun _ _ y hy _ ht =>
    ht.eventually ((ha y (h.subset hy)).eventually_analyticAt.and
      ((ha y (h.subset hy)).continuousAt.eventually (ho.mem_nhds (hg (h.subset hy)))))

namespace Carrier
variable (D : Carrier J)

lemma lower_arg (hi : t ≤ i) (z : Point n Y) : D.arg t (lowerPoint i z) = D.arg t z := by
  simp [arg,lowerPoint,hi]

lemma halo (hi : t ≤ i) (h : T.Inputs bg J K ord) (e b R : ℝ) :
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (D.arg t) v.2 ∧
      D.arg t v.2 ∈ (half (T.tag v.1) b).region ∧ R ≤ ‖D.arg t v.2‖ ∧
        ‖D.arg t (T.point ord v.1)‖ ≤ 5/4*‖D.arg t v.2‖ := by
  have hu := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hs := ((T.re_large t 0).const_mul_atTop D.pos).comp hu
  have hg := (T.coord_gap ord i e hi).norm
  rw [norm_zero] at hg
  have ha : ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ D.val v.2.2 ∧ ‖D.val v.2.2-(D.rate:ℂ)‖ ≤ D.rate/16 := by
    refine h.band.halo_compact i e fun _ _ y hy _ ht => ?_
    have hh := D.analytic y (h.subset hy)
    have hh' := (hh.continuousAt.sub (continuousAt_const (y:=(D.rate:ℂ)))).norm
    change ContinuousAt (fun z => ‖D.val z-(D.rate:ℂ)‖) y at hh'
    exact ht.eventually (hh.eventually_analyticAt.and (hh'.eventually_le_const (by change ‖D.val y-(D.rate:ℂ)‖ < D.rate/16; linarith [D.near y (h.subset hy),D.pos])))
  filter_upwards [ha,(T.halo_zone ord i e).eventually (h.band.higher (Fin.zero_le _)).mem,
    hu.eventually (T.sign_eq t 0),hs.eventually_gt_atTop (4*max 1 b),hs.eventually_ge_atTop (2*R),
    hs.eventually_ge_atTop (100*D.rate),hg.eventually_le_const one_pos] with v ha hy htag hb hv hq hg
  simp only [Function.comp_apply] at hb hv hq
  let a := D.val v.2.2
  let c := (D.rate:ℂ)
  let z := c*T.Z t v.1
  let w := D.arg t v.2
  have hnorm : ‖c‖ = D.rate := by rw [Complex.norm_real,Real.norm_of_nonneg D.pos.le]
  have hz : ‖z‖ = D.rate*‖T.Z t v.1‖ := by unfold z; rw [norm_mul,hnorm]
  have hr : z.re = D.rate*T.re t v.1 := by simp [z,c,Complex.mul_re,Moving.re]
  have hlarge : D.rate*T.re t v.1 ≤ ‖z‖ := hr.symm.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have him : 0 ≤ Interior.Contour.im (T.tag v.1) z := by
    rw [show T.tag v.1 = _ from htag,show z = _*_ from rfl,Interior.Contour.im_mul]
    exact mul_nonneg D.pos.le (Interior.Contour.sign_im _)
  have hval : ‖a‖ ≤ 2*D.rate := by linarith [norm_sub_norm_le a c,D.pos,ha.2]
  have hnear : ‖w-z‖ ≤ ‖z‖/12 := by
    rw [show w-z = a*(v.2.1 t-T.Z t v.1)+(a-c)*T.Z t v.1 by unfold w z arg a; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h1 := mul_le_mul_of_nonneg_left hg (norm_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg (T.Z t v.1))
    change ‖a-c‖*‖T.Z t v.1‖ ≤ D.rate/16*‖T.Z t v.1‖ at h2
    linarith only [h1,h2,hq,hlarge,hval,hz,D.pos]
  have hn := norm_sub_norm_le z w
  rw [norm_sub_rev] at hn
  have h₁ := neg_le_of_abs_le ((Interior.Contour.im_le (T.tag v.1) _).trans hnear)
  rw [Interior.Contour.im_sub] at h₁
  have h₂ := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnear)
  rw [Complex.sub_re] at h₂
  have hsect : w ∈ (half (T.tag v.1) b).region := by
    apply Interior.Contour.enter <;> linarith [norm_nonneg z,D.pos]
  refine ⟨(ha.1.comp_of_eq analyticAt_snd rfl).mul
    (((ContinuousLinearMap.proj t : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst),
    hsect,by linarith [norm_nonneg z],?_⟩
  have ht : ‖D.val (ord v.1)‖ ≤ 21/20*D.rate := by
    linarith [norm_sub_norm_le (D.val (ord v.1)) c,D.near _ (h.subset hy)]
  change ‖D.val (ord v.1)*T.Z t v.1‖ ≤ 5/4*‖w‖
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (T.Z t v.1)),norm_nonneg z]

end Carrier
end Hilbert16.Flags.Layout.Canvas
