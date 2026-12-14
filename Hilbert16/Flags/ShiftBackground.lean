module

public import Hilbert16.Flags.ShiftProxy

@[expose] public section

/-! Recovering backgrounds from moving scale inputs. The
logarithmic correction uses the inverse of a dependent scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α β : Type} {B J : Box} {D : System α} {V : System β}
  {G : StateGraph D B} {H : StateGraph V J} {bh : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {g : J.X × J.Y → B.X × B.Y} (h : H.Linked bh)
include h

lemma Linked.inverse_scale {i : Fin (V.n+1)} (hi : V.M.dep i) :
    H.W.Regular (H.W.Z i.rev)⁻¹ := by
  obtain ⟨u,hu,he⟩ := h.probe.independent h.analytic i hi
  let v := ∑ j, V.M.coeff i j • H.W.Z j.rev
  have hr : v ∈ H.W.forms :=
    H.W.forms.sum_mem (fun j _ => H.W.forms.smul_mem _ (H.W.scale_mem j.rev))
  have hw := H.W.corrected.add_mem (Scales.forms_le_corrected hr) ((H.W.read_ordinary hu).congr he.symm).corrected
  refine (Scales.corrected_exp (H.W.corrected.neg_mem hw)).choose_spec.2.congr (.of_forall fun w => ?_)
  have hx : 0 < H.W.Z i.rev w := by
    simp only [W,System.W,comp_apply,Fin.rev_rev,V.dependent hi,Real.exp_pos]
  simp only [comp_apply,Pi.neg_apply,Pi.add_apply,Pi.inv_apply,Real.exp_neg,v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← H.dependent_log hi,Real.exp_log hx]

theorem Linked.background_read (P : G.chart.Slide H bh g) {i : Fin (D.n+1)} (hi : D.M.dep i) :
    (D.bg i ∘ G.state) ∘ g ∈ (H.presented bh).ring := by
  let R := rateSlide P
  let j := R.index i
  have hj := R.dep i hi
  let S := H.presented bh
  let v := fun k => G.W.Z k.rev ∘ g - H.W.Z (R.index k).rev
  have hy := h.inverse_scale hj
  have ht : Tendsto (H.W.Z j.rev)⁻¹ J.nearby (𝓝 0) :=
    Box.tendsto_nearby (tendsto_inv_atTop_zero.comp (H.W.grows _ _))
      (((hy.analytic H.scales_analytic).filter_mono J.ranges_le_nearby).mono fun _ hw => hw.continuousAt)
  let f := (fun _ => (1:ℝ)) + v i * (H.W.Z j.rev)⁻¹
  have hf : f ∈ S.ring := S.ring.add_mem S.ring.one_mem (S.ring.mul_mem (P.offset i) (h.probe.regular_signed hy))
  have hu : Tendsto f J.nearby (𝓝 1) := by
    convert ((P.small i).mul ht).const_add 1 using 1
    · rfl
    simp
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hv : Real.log ∘ f ∈ S.ring :=
    h.probe.operates (F := fun w _ => f w) (b := fun _ => 1) (s := fun z => Real.log (p z))
      (fun _ => hf) (tendsto_pi_nhds.mpr fun _ => hu) ((analyticAt_log one_pos).comp_of_eq (p.analyticAt _) rfl)
  obtain ⟨q,hq,he⟩ := h.probe.independent h.analytic j hj
  have ha := S.germ (mem (h.probe.presented_ordinary hq)) he.symm
  have hc : (∑ k, D.M.coeff i k • v k) ∈ S.ring :=
    S.ring.sum_mem (fun k _ => S.ring.mul_mem (S.constants _) (P.offset k))
  refine S.germ (S.ring.sub_mem (S.ring.add_mem ha hv) hc) (.of_forall fun w => ?_)
  have hx : 0 < G.W.Z i.rev (g w) := by
    simp only [W,System.W,comp_apply,Fin.rev_rev,D.dependent hi,Real.exp_pos]
  have hz : 0 < H.W.Z j.rev w := by
    simp only [W,System.W,comp_apply,Fin.rev_rev,j,V.dependent hj,Real.exp_pos]
  have he : f w = G.W.Z i.rev (g w) / H.W.Z j.rev w := by
    change 1 + (G.W.Z i.rev (g w) - H.W.Z j.rev w) * (H.W.Z j.rev w)⁻¹ = _
    field_simp
    ring
  have hd : V.M.coeff j = R.carry (D.M.coeff i) := faithful_slide P i hi
  simp only [Pi.add_apply,Pi.sub_apply,comp_apply,he,Real.log_div hx.ne' hz.ne',G.dependent_log hi,
    H.dependent_log (i := j) hj,hd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,mul_sub,Finset.sum_sub_distrib]
  rw [R.carry_dot]
  ring

end Hilbert16.Insertion.StateGraph


