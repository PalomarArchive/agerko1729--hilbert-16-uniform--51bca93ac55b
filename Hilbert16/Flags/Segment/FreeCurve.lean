module

public import Hilbert16.Flags.Segment.Restore
public import Hilbert16.Flags.TargetOpen

@[expose] public section

/-! Free logarithmic scales do not depend on the ordinary
background. Their exact holomorphic germs and the velocity
bounds on a moving sector also apply to weak masters. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

variable [l.NeBot] {j : Fin (n+1)}
  (h : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hj : j ≤ i) (hf : ¬L.dep j)
include h hc hj hf

lemma MasterTrial.free_log : ∀ᶠ x in ℛ,AnalyticAt ℂ (L.path (T.a x.1) (T.b x.1) j) x.2 := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,_⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  obtain ⟨C,hm⟩ := S.control B
  have hz := hP.zone
  have hu := (S.forward_bounds (hz.mono (fun _ h => h.1.2.1))).grows i
  filter_upwards [hP,hz,hm,S.rates,P.front_strip C 2 i,
    hu.eventually_gt_atTop 0] with x he hz hm hr ha hu
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (S.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu];exact hz.1.2.1
  have hh := (ha _ hm hz.1.1 _ hs).2.2 _ hj
  have hv : L.path (P.anchor x) (S.test x) j = L.path (T.a x.1) (T.b x.1) j := by
    rw [he.1]
    exact funext fun _ => L.free_path_independent _ _ _ _ hf
  rwa [point_re_im,hv,he.2.2] at hh

lemma MasterTrial.free_speed [m.NeBot] (hA : 0 < A) :
    ExpBound ℛ (T.re i) (fun x => fderiv ℝ (sectionAt x.1 (T.Z j)) x.2) := by
  let b := 1+1/A
  have hb : 0 < b := by unfold b;positivity
  have ht := T.zone_le hj 0
  refine ⟨2*b,?_⟩
  filter_upwards [h.free_log hc hj hf,T.re_buffer hA hj 0,(T.log_small j 0 one_pos).filter_mono ht,
    (T.re_exp j 0).filter_mono ht,T.here 0 (T.zone i),
    (T.val_large j 0 _).eventually (Defects.poly_exp 2 2 (by norm_num : (0:ℝ)<1/2))]
    with x ha hr hl he hx hy
  let D := T.D x.1
  have hs := D.sector_mono hj (D.zone_sector i hx.1)
  let f := L.path (T.a x.1) (T.b x.1) j
  have hz : ‖T.Z j x‖ ≤ Real.exp (b*T.re i x) := by
    rw [Z,TestPath.Z,Complex.norm_exp,Real.exp_le_exp]
    rw [one_mul] at hl
    exact hl.trans ((le_abs_self _).trans hr)
  have hp := D.rates j _ hs.1
  have hu : 2*L.rate (T.a x.1) (T.b x.1) j x.2.re ≤ Real.exp (b*T.re i x) := by
    change 2*(T.val j x)^2 ≤ Real.exp (1/2*T.val j x) at hy
    rw [one_div_mul_eq_div] at hy
    calc
      _ ≤ 2*(T.val j x)^2 := by
        apply mul_le_mul_of_nonneg_left (hp.upper.trans ?_) two_pos.le
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1:ℝ)≤16).trans hp.large) (by norm_num)
      _ ≤ b*T.re i x := hy.trans (he.trans ((le_abs_self _).trans hr))
      _ ≤ _ := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.exp_pos _).le
  intro v hv
  have hd := (D.motion j).derivative _ (D.strip_mem hs) v hv
  have hw := ((ha.restrictScalars (𝕜:=ℝ)).differentiableAt.hasFDerivAt.cexp).fderiv
  change ‖fderiv ℝ (fun z => Complex.exp (f z)) x.2 v‖ ≤ _
  rw [hw,smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_mul hz (hd.trans hu) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [←Real.exp_add];congr 1;ring)

end Hilbert16.Flags.Layout.Moving
