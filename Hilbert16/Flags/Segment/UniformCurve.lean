module

public import Hilbert16.Flags.Segment.VectorCurve
public import Hilbert16.Flags.Segment.FreeCurve
public import Hilbert16.Flags.Segment.TrackCosts

@[expose] public section

/-! The independent input curve is smooth at receding
places and carries only the costs of its ordinary slots. -/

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

open Response CauchyGreen
variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (ht : T.Restores bg i g)
local notation "γ" => T.independentCurve i g
include h hc

lemma MasterTrial.independent_hol : ∀ᶠ x in ℛ,∀ j,AnalyticAt ℂ (fun z => (γ x z).1 j) x.2 := by
  classical
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i ∧ ¬L.dep j
  · filter_upwards [h.free_log hc hj.1 hj.2] with x hx
    simp only [independentCurve,ite_eq_left hj]
    exact hx.cexp
  exact .of_forall fun x => by simp only [independentCurve,ite_eq_right hj];exact analyticAt_const

include ht

lemma Restores.independent_smooth : ∀ᶠ x in ℛ,ContDiffAt ℝ 1 (γ x) x.2 := by
  filter_upwards [h.independent_hol hc,eventually_all.mpr ht.smooth] with x ha hb
  exact (contDiffAt_pi.mpr fun j => (ha j).restrictScalars.contDiffAt).prodMk (contDiffAt_pi.mpr hb)

variable [m.NeBot]
lemma Restores.independent_speed (hA : 0 < A) :
    ExpBound ℛ (T.re i) (fun x => fderiv ℝ (γ x) x.2) := by
  classical
  have hu := T.re_large i 0
  have ha (j) : ExpBound ℛ (T.re i) (fun x => fderiv ℝ (fun z => (γ x z).1 j) x.2) := by
    by_cases hj : j ≤ i ∧ ¬L.dep j
    · simp only [independentCurve,ite_eq_left hj];exact h.free_speed hc hj.1 hj.2 hA
    simp only [independentCurve,ite_eq_right hj,fderiv_const_apply]
    exact ExpBound.const hu 0
  have hb (j) : ExpBound ℛ (T.re i) (fun x => fderiv ℝ (fun z => (γ x z).2 j) x.2) := by
    obtain ⟨C,hC⟩ := ht.bound j
    exact ExpBound.bounded hu hC
  obtain ⟨D,_,hd⟩ := ExpBound.common hu ha
  obtain ⟨E,_,he⟩ := ExpBound.common hu hb
  refine ⟨max D E,?_⟩
  filter_upwards [hd,he,ht.independent_smooth h hc,hu.eventually_ge_atTop 0] with x hd he hv hu
  refine speed_vector (hv.differentiableAt one_ne_zero) (Real.exp_pos _).le ?_ ?_
  · exact fun j => (hd j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
  exact fun j => (he j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))

lemma Restores.independent_defect :
    T.Costs i 0 (T.zone i) (magnitude (fun x => wirtinger (γ x) x.2)) := by
  let A := fun j => delta (fun x => (g x).2 j)
  have he := Costs.sum (Finset.univ : Finset ι) (fun j _ => (ht.defect j).magnitude)
  refine he.of_le ?_
  filter_upwards [ht.independent_smooth h hc,h.independent_hol hc] with x hv ha
  rw [norm_magnitude,Finset.sum_apply]
  have hh := defect_vector (hv.differentiableAt one_ne_zero) (fun j => (ha j).differentiableAt)
  change ‖wirtinger (γ x) x.2‖ ≤ ∑ j,‖A j x‖ at hh
  exact hh.trans (by
    change _ ≤ ‖∑ j,(‖A j x‖:ℂ)‖
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)])

end Hilbert16.Flags.Layout.Moving
