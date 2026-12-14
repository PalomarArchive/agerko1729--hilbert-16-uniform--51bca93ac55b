module

public import Hilbert16.Flags.GraphDerivative

@[expose] public section

/-! The convergent algebra of signed monomials and analytic germs
satisfies the differential and center rules on total flag graphs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {B : Box} {D : System α}

namespace StateGraph
variable (G : StateGraph D B) {A : B.Axis} {F : B.Scalar} {m : ℕ}

def Regular := G.W.Differential ∧ G.W.AnalyticRead G.state

theorem regular_lower (hg : G.Regular) (hf : G.W.Regular F) (C : A.Contacts F m) :
    ∃ H : StateGraph D A.rest, H.Regular ∧ H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      G.W.Pull H.W (embed C) := by
  obtain ⟨H,hc,h⟩ := G.lower C
  have he : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr h
  have ha : Box.Axis.Aligned (A := A) G.W H.W C.base := by
    intro i
    exact he.symm.fun_comp (D.W.Z i)
  have hk := hf.jet hg.1 (m-1) A.dir
  have ht := A.root_contact C
  have hp := ht.pull ha hg.1 hk
  have hv := ht.differential ha hg.1 hk
  refine ⟨H,⟨hv,?_⟩,hc,he,hp⟩
  exact (hp.read hg.1.analytic hv.analytic hg.2).congr (he.symm.fun_comp Prod.snd)

end StateGraph

def regularAlgebra (B : Chart) : Subring B.Scalar where
  carrier := B.W.Regular
  zero_mem' := B.W.regular_const 0
  one_mem' := B.W.regular_const 1
  neg_mem' := Scales.Regular.neg
  add_mem' := Scales.Regular.add
  mul_mem' := Scales.Regular.mul

def regularRules : GraphRules where
  algebra := regularAlgebra
  good := StateGraph.Regular
  subseq _ hg _ _ := ⟨⟨(fun i => ⟨(hg.1 i).analytic,(hg.1 i).regular⟩),hg.2⟩,rfl⟩
  ordinary G _ _ h := G.W.regular_ordinary h
  analytic _ hg _ h := (Scales.Regular.analytic h hg.1.analytic).filter_mono (Box.ranges_le_nearby _)
  jet _ hg _ h k v := Scales.Regular.jet h hg.1 k v
  normalize _ _ _ h a := Scales.Regular.normalize h a
  order _ hg _ h := Scales.Regular.order h hg.1.analytic
  lower G hg _ hf _ _ C := by
    obtain ⟨H,hh,hc,he,hp⟩ := G.regular_lower hg hf C
    exact ⟨H,hh,hc,he,fun _ hu => hp.regular hg.1.analytic hh.1.analytic hu⟩

theorem StateGraph.Regular.pulls {G : StateGraph D B} (h : G.Regular)
    {β : Type} {E : System β} {C : Box} {H : StateGraph E C} (h' : H.Regular)
    {r : B.Change C} (hr : G.W.Pull H.W r.map) : regularRules.Pull G.chart H.chart r :=
  fun hf => GraphRules.Signed.intro H h' (hr.regular h.1.analytic h'.1.analytic hf.mem)

end Hilbert16.Insertion


