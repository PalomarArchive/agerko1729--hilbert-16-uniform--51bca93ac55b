module

public import Hilbert16.Insertion.Plan.Execute
public import Hilbert16.Insertion.Plan.LiftRate
public import Hilbert16.Insertion.Plan.Coefficient

@[expose] public section

/-! Transport all mixed derivatives of every suppressed coefficient through the ordered solves. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)

namespace Replay
variable {E} {c : ℝ} (R : E.Replay c) (hc : 0 < c)
  (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}

abbrev Q := R.run.Q
abbrev Z := R.Q.Z
abbrev mark := R.Q.shadow (B.native ∘ E.x) R.ξ
abbrev pre (j : ℕ) := C.valueCoeff j ∘ v.W.original ∘ E.M.project ∘ R.Q.ref v.states
abbrev post (j : ℕ) := C.valueCoeff j ∘ v.W.original ∘ E.M.project ∘ R.Q.forward

include d w hc in
theorem gap (hj : j ≤ m) (l : ℕ) :
    Implicit.Jets atTop (clock E.N) c R.mark R.Z.box.atHit l (R.pre j) (R.post j) := by
  have hf := (C.coeff_core d w hj).pre v.W.original (v.W.goes v.c)
  have he := E.adjusted.move R.project (hc.trans_le R.bound) hf l
  exact R.run.pull le_rfl (jets_weaken he R.bound)

include d w hc hv hm in
theorem low_rate (hj : j < m) (l : ℕ) : JetRate atTop (clock E.N) R.Z.box.atHit 0 l c (R.post j) := by
  have ht := E.S.index_inc.tendsto_atTop
  have ha := (coeff_jets d w hv hm hj l).rate ht (R.Q.old_eq R.matched) c
  have hu := time E.N
  have he := R.Q.old_near R.matched (B.box.hits.comp ht)
  have hp : JetRate atTop (clock E.N) R.mark 0 l c (R.pre j) :=
    (rate_pre hu R.Q.old hc.le ha).congr (he.mono fun _ h => h.symm.fun_comp (C.valueCoeff j ∘ v.W.original))
  have hg := R.gap d w hc hj.le l
  exact (JetGap.compared hg).transfer hu le_rfl hp (JetRate.of_jets (jets_symm hg))

include d w hc hv in
theorem top_controlled (hs : JetTest.Smooth R.Z.box (R.post m)) : JetTest.Controlled R.Z.box (R.post m) := by
  have h : K.Signed B.chart (C.valueCoeff m ∘ v.address) :=
    .intro B.graph B.good (hv _ (C.signed_coeff m).mem)
  have ht := (v.W.goes v.c).comp v.goes
  have htop := C.C.top.comp (ht.prodMk (C.C.base_limit.comp ht))
  obtain ⟨g,_,hg⟩ := h.differentiated.bounded (bounded_of_limit htop)
  have he : (C.valueCoeff m ∘ v.W.original) ∘ v.p =ᶠ[B.box.nearby] C.valueCoeff m ∘ v.address := .rfl
  exact (R.Q.transfer (N:=E.N) R.matched (B.box.hits.comp E.S.index_inc.tendsto_atTop) he hg hs
    (fun l => ⟨c,hc,jets_symm (R.gap d w hc le_rfl l)⟩)).controlled

end Replay
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre
