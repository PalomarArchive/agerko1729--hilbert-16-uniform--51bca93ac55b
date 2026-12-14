module

public import Hilbert16.Flags.OffsetDecay

@[expose] public section

/-! Constructing represented scale offsets from actual displacements
in the bounded parts of their logarithmic relations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box}
  (H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

def dependentLevels (i : {j // D.M.dep j}) := H.W.Z i.1.rev
def Offset (f : B.Scalar) := OffsetDecay B.nearby H.dependentLevels f
def Increment (f : B.Scalar) := f ∈ (H.presented bg).ring ∧ H.Offset f

variable {H bg} {f g : B.Scalar} (h : H.Linked bg)
include h in
lemma Linked.dependent_value {i : Fin (D.n+1)} (hi : D.M.dep i) :
    H.W.Z i.rev ∈ (H.presented bg).ring := by
  obtain ⟨u,hu,he⟩ := h.probe.independent h.analytic i hi
  let v := ∑ j, D.M.coeff i j • H.W.Z j.rev
  have hr : v ∈ H.W.forms :=
    H.W.forms.sum_mem (fun j _ => H.W.forms.smul_mem _ (H.W.scale_mem j.rev))
  have hw := H.W.corrected.add_mem (Scales.forms_le_corrected hr) ((H.W.read_ordinary hu).congr he.symm).corrected
  refine h.probe.regular_signed ((Scales.corrected_exp hw).choose_spec.2.congr (.of_forall fun w => ?_))
  simp only [comp_apply,Pi.add_apply,v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,W,System.W,Fin.rev_rev,D.dependent hi,push]

namespace Increment

lemma limit (hf : H.Increment bg f) : Tendsto f B.nearby (𝓝 0) := OffsetDecay.limit hf.2
lemma zero : H.Increment bg 0 := ⟨(H.presented bg).ring.zero_mem,OffsetDecay.zero⟩
lemma congr (hf : H.Increment bg f) (he : f =ᶠ[B.nearby] g) : H.Increment bg g :=
  ⟨(H.presented bg).germ hf.1 he,OffsetDecay.congr hf.2 he⟩
lemma add (hf : H.Increment bg f) (hg : H.Increment bg g) : H.Increment bg (f+g) :=
  ⟨(H.presented bg).ring.add_mem hf.1 hg.1,OffsetDecay.add hf.2 hg.2⟩
lemma mul (hf : H.Increment bg f) (hg : g ∈ (H.presented bg).ring) {c} (ht : Tendsto g B.nearby (𝓝 c)) :
    H.Increment bg (f*g) := ⟨(H.presented bg).ring.mul_mem hf.1 hg,OffsetDecay.mul hf.2 ht⟩
lemma smul (hf : H.Increment bg f) (c : ℝ) : H.Increment bg (c • f) :=
  ⟨(H.presented bg).ring.mul_mem ((H.presented bg).constants c) hf.1,OffsetDecay.smul hf.2 c⟩

lemma sum {I : Type} {F : I → B.Scalar} (t : Finset I) (hf : ∀ i ∈ t,H.Increment bg (F i)) :
    H.Increment bg (∑ i ∈ t,F i) :=
  ⟨(H.presented bg).ring.sum_mem (fun i hi => (hf i hi).1), OffsetDecay.sum t (fun i hi => (hf i hi).2)⟩

include h in
lemma exp (hf : H.Increment bg f) : H.Increment bg (fun w => Real.exp (f w) - 1) := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  exact ⟨h.probe.operates (F := fun w _ => f w) (b := fun _ => 0) (s := fun u => Real.exp (p u)-1)
    (fun _ => hf.1) (tendsto_pi_nhds.mpr fun _ => hf.limit) ((p.analyticAt _).rexp.sub analyticAt_const),
    OffsetDecay.exp hf.2⟩

include h in
lemma scale (hf : H.Increment bg f) {i} (hi : D.M.dep i) : H.Increment bg (H.W.Z i.rev * f) :=
  ⟨(H.presented bg).ring.mul_mem (h.dependent_value hi) hf.1,OffsetDecay.scale hf.2 ⟨i,hi⟩⟩

end Increment
include h

theorem Linked.offsets {F : B.X × B.Y → Space D.f}
    (he : Prod.fst ∘ F =ᶠ[B.nearby] Prod.fst ∘ H.push)
    (hb : ∀ i,D.M.dep i → H.Increment bg (D.bg i ∘ Prod.snd ∘ F - D.bg i ∘ H.state))
    (i : Fin (D.n+1)) : H.Increment bg (D.node i ∘ F - H.W.Z i.rev) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hu (j) : H.Increment bg (D.M.coeff i j • (D.node j ∘ F - H.W.Z j.rev)) := by
        by_cases hj : D.M.coeff i j = 0
        · rw [hj,zero_smul]; exact Increment.zero
        exact (ih _ ((D.M.coeff_le_child hj).trans_lt (D.M.child_lt hi))).smul _
      have hv := (Increment.sum Finset.univ fun j _ => hu j).add (hb i hi)
      refine ((hv.exp h).scale h hi).congr (.of_forall fun w => ?_)
      simp only [W,System.W,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,comp_apply,Fin.rev_rev,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,D.dependent hi,push,
        mul_one,← Real.exp_add]
      congr 2
      ring
    refine Increment.zero.congr (he.mono fun w hw => ?_)
    simp only [W,System.W,Pi.sub_apply,comp_apply,Fin.rev_rev,D.free_node hi,Pi.zero_apply]
    exact (sub_eq_zero.mpr (congrFun hw _)).symm

theorem Linked.offset_proxy {G : StateGraph D B} (he : Prod.fst ∘ G.push =ᶠ[B.nearby] Prod.fst ∘ H.push)
    (hb : ∀ i,D.M.dep i → H.Increment bg (D.bg i ∘ G.state - D.bg i ∘ H.state)) :
    G.Approximates H bg := by
  have hl (i) : H.Increment bg (G.W.Z i - H.W.Z i) := by
    simpa only [Fin.rev_rev,W,System.W] using h.offsets he hb i.rev
  exact ⟨h,fun i => (hl i).1,fun i => (hl i).limit⟩

end Hilbert16.Insertion.StateGraph

