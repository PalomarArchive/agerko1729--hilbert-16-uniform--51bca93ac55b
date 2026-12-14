module

public import Hilbert16.Insertion.HorizontalSlope
public import Hilbert16.Insertion.ActiveTrials
public import Hilbert16.Insertion.WidthShift
public import Hilbert16.Insertion.WalkWidths

@[expose] public section

/-! Comparing the physical arguments of all inserted slots
before and after the transverse shift. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

variable (W : Workspace C.lower D) {ι : Type*} {l : Filter ι} {L : Floor l}
    {x y : ι → W.Inputs} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) (d : K.Differential) (w : K.WidthRules)
    {M : ℝ} (hm : ∀ᶠ i in l, |C.site.w (σ i)| ≤ M * L.r i)
include d w hσ hm

theorem state_move :
    ∃ b : ℝ, ∀ᶠ i in l, ‖X.graph.state (X.box.atHit (σ i)) - C.H.state (A.rest.atHit (σ i))‖ ≤ b * L.r i := by
  have ht := (w.tame X.graph X.good).comp (realize_slope C.C (C.pivot_core d w).slope) (realize_limit C.C)
  obtain ⟨b,hb,U,hU,he⟩ := ht.horizontal_pair
  have hc := A.rest.hits.comp hσ
  have hu := hc.prodMk ((Axis.w_limit C.C).comp hσ)
  have hv := hc.prodMk (tendsto_const_nhds (x := (0:ℝ)))
  refine ⟨b*M,?_⟩
  filter_upwards [hu.eventually hU,hv.eventually hU,hm,hσ.eventually (realize_hit C.C),
    hc.eventually (C.agree.filter_mono A.rest.ranges_le_nearby)] with i ha ht hm hi heq
  have hh := he _ ha _ ht rfl
  change ‖X.graph.state (realize C.C (A.rest.atHit (σ i),A.w F m (σ i))) -
    X.graph.state (StateGraph.embed C.C (A.rest.atHit (σ i)))‖ ≤ b * ‖(_,_) - (_,_)‖ at hh
  rw [hi,← show C.H.state (A.rest.atHit (σ i)) = X.graph.state (StateGraph.embed C.C (A.rest.atHit (σ i))) from congrArg Prod.snd heq] at hh
  simp only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hm hb).trans_eq (mul_assoc _ _ _).symm)

theorem physical_move (he : ∀ᶠ i in l, W.original (x i) = A.rest.atHit (σ i))
    (he' : ∀ᶠ i in l, (C.upper W).original (C.raise W (y i,A.z (σ i))) = X.box.atHit (σ i))
    (hd : ∀ᶠ i in l, ‖y i - x i‖ ≤ L.r i) :
    ∃ b : ℝ, ∀ᶠ i in l, ‖(C.upper W).physical (C.raise W (y i,A.z (σ i))) - W.physical (x i)‖ ≤ b * L.r i := by
  obtain ⟨b,hb⟩ := C.state_move hσ d w hm
  let J := W.slots.split.symm.toContinuousLinearMap
  refine ⟨max 1 (‖J‖ * max b 1),?_⟩
  filter_upwards [he,he',hb,hd,L.pos] with i hi hj hs hr hp
  have ht : ‖(y i).1 - (x i).1‖ ≤ L.r i := (norm_fst_le (y i-x i)).trans hr
  have hu : ‖(y i).2.2.1 - (x i).2.2.1‖ ≤ L.r i :=
    ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le (y i - x i)))).trans hr
  rw [Prod.norm_def,max_mul_of_nonneg _ _ hp.le,one_mul]
  refine max_le_max ht ?_
  change ‖J (X.graph.state ((C.upper W).original _),_) - J (C.H.state (W.original _),_)‖ ≤ _
  rw [hi,hj,← map_sub,mul_assoc]
  refine (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def,max_mul_of_nonneg _ _ hp.le,one_mul]
  exact max_le_max hs hu

end Hilbert16.Insertion.Vertex.Centre
