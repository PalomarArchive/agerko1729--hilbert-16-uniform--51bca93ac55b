module

public import Hilbert16.Flags.TrialOverlap

@[expose] public section

/-! Increasing the Taylor order preserves the padded
angular margin and the selected exact solution. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

lemma series_succ (e : ℕ) (x : β) : R.series v (e+1) x = R.series v e x+R.piece v (e+3) x := by
  unfold series
  rw [Fin.sum_univ_castSucc]
  rfl

lemma piece_le (x : β) (j : ℕ) : ‖R.piece v j x‖ ≤ |v x|^j * ‖R.solved j x‖ := by
  have hj : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [piece,norm_smul,norm_mul,norm_pow,norm_I,one_pow,one_mul,TrialSegment.divided,norm_div,norm_pow,
    Real.norm_eq_abs,Real.norm_of_nonneg (zero_le_one.trans hj)]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hj) (norm_nonneg _)

variable {t v} {e : ℕ}
lemma height_dominates (hv : Tendsto v m (𝓝 0)) (h : d ≤ e) :
    (fun x => |v x|^e) =O[m] (fun x => |v x|^d) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hv.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hx
  simp only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg _) hx h

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp

theorem series_tail (hv : Tendsto v m (𝓝 0)) (h : d ≤ e) :
    (R.series v e - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  induction e,h using Nat.le_induction with
  | base => rw [sub_self]; exact isLittleO_zero _ _
  | succ e he ih =>
    have hj := (R.limits hg hs hp (e+3) (by omega)).1.norm
    rw [norm_zero] at hj
    have he' : R.piece v (e+3) =o[m] (fun x => |v x|^(e+3)) := by
      refine isLittleO_iff.mpr fun ε hε => ?_
      filter_upwards [hj.eventually_le_const hε] with x hx
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),mul_comm]
      exact (R.piece_le v _ _).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    refine (ih.add (he'.trans_isBigO (height_dominates hv (by omega)))).congr ?_ (fun _ => rfl)
    intro x
    change R.series v e x-R.series v d x+R.piece v (e+3) x = R.series v (e+1) x-R.series v d x
    rw [series_succ];ring

theorem Padded.refine {C D : ℝ} (hv : Tendsto v m (𝓝 0)) (hd : 0 < d) (he : d ≤ e)
    (ht : ∀ᶠ x in m,(R.stream v t d x).close C) (hu : ∀ᶠ x in m,(R.stream v t e x).close D)
    (hr : R.Padded v t d) : R.Padded v t e := by
  let X := R.predictor v t d
  let Y := R.predictor v t e
  have ha := R.recedes hg hs hp hv (R.predicts ht)
  have hb := R.recedes hg hs hp hv (R.predicts hu)
  have hX : X.TargetJets bg _ := request_jets P.far _ hg ha hd
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hb (hd.trans_le he)
  obtain ⟨ε,hε,hh⟩ := hr
  have hj : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^(d+3)) := by
    refine IsBigO.of_bound ‖w‖ ?_
    filter_upwards [(R.series_tail hg hs hp hv he).bound one_pos] with x hx
    change ‖t x+R.series v e x • w-(t x+R.series v d x • w)‖ ≤ ‖w‖ * ‖|(Flags.point (P.u x) (v x)).im|^(d+3)‖
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,point_im,mul_comm]
    rw [one_mul] at hx
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg w)
  refine ⟨ε/2,half_pos hε,hX.compare (U := Y) ha hg hs rfl rfl hY.reach d hj (by positivity) (half_pos hε) ?_⟩
  rw [show 1+ε/2+ε/2=1+ε by ring]
  exact hh

theorem Captured.agree (hv : Tendsto v m (𝓝 0)) (he : d ≤ e)
    (h : R.Captured v t d (d+1) W₀) (h' : R.Captured v t e (e+1) W₀) :
    R.selection v t d =ᶠ[m] R.selection v t e := by
  have ha := h'.residual.trans_isBigO (height_dominates hv (show d+1 ≤ e+1 by omega))
  have hb := (R.series_tail hg hs hp hv he).trans_isBigO (height_dominates hv (show d+1 ≤ d+3 by omega))
  filter_upwards [h.unique,h'.zero,(ha.add hb).bound one_pos] with x hx hz hu
  refine (hx _ ?_ hz).symm
  rw [dist_eq_norm]
  simpa only [Pi.sub_apply,Pi.add_apply,sub_add_sub_cancel,one_mul,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using hu

end Hilbert16.Flags.Layout.ArcCenters.RootArc
