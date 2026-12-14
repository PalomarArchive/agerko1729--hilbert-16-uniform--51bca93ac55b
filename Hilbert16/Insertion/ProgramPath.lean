module

public import Hilbert16.Insertion.ProgramReads

@[expose] public section

/-! The collected slots of an elementary program are visible in
powers of its floor on the output subsequence. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y Z : Vertex K} {S : X.fields} {U : Y.fields} {L : HitFloor}
  {σ τ : ℕ → ℕ} {g : Y.points → X.points} {p : Z.points → Y.points}

def Path.Visible (h : Path X Y σ g) (L : HitFloor) :=
  ∀ u ∈ h.widths, (L.pull h.inc.tendsto_atTop).Visible (Y.chart.values (u ∘ Y.graph.push))

theorem Path.Visible.append {h : Path X Y σ g} {k : Path Y Z τ p}
    (hu : h.Visible L) (hv : k.Visible (L.pull h.inc.tendsto_atTop)) : (h.append k).Visible L := by
  rintro u (⟨v,ht,rfl⟩|ht)
  · refine ((hu v ht).pull k.inc.tendsto_atTop).congr ?_
    filter_upwards [Z.box.hits.eventually (k.square.filter_mono Z.box.ranges_le_nearby),k.hit] with i hi he
    exact congrArg v ((congrArg Y.graph.push he.symm).trans hi.symm)
  exact hv u ht

theorem Program.path (h : Program K X L S Y U σ g) : ∃ P : Path X Y σ g, P.Visible L := by
  induction h with
  | evaluate =>
    exact ⟨⟨strictMono_id,Eventually.of_forall fun _ => rfl,tendsto_id,
      Eventually.of_forall fun _ => analyticAt_id,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | sub X L S σ hs =>
    exact ⟨⟨hs,Eventually.of_forall fun _ => rfl,tendsto_id,
      Eventually.of_forall fun _ => analyticAt_id,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | param X L S P hp =>
    exact ⟨⟨P.inc,Eventually.of_forall fun _ => rfl,P.goes X.box,
      Eventually.of_forall fun z => (P.old X.box).analyticAt z,_,∅,.empty _,.rfl⟩,fun _ h => h.elim⟩
  | slot X L S P hp hv =>
    refine ⟨⟨P.inc,Eventually.of_forall P.hit,P.goes,Eventually.of_forall P.old.analyticAt,
      P.slots,{P.T.width},.one P,Eventually.of_forall P.square⟩,?_⟩
    rintro _ rfl
    exact hv
  | root X L S _ ht hit hh he _ =>
    exact ⟨⟨strictMono_id,hit,ht.plan_goes,ht.plan_analytic,_,∅,.empty _,he⟩,fun _ h => h.elim⟩
  | append _ _ _ ih ik =>
    obtain ⟨P,hp⟩ := ih
    obtain ⟨Q,hq⟩ := ik
    exact ⟨P.append Q,hp.append hq⟩
  | germ _ he ih =>
    obtain ⟨P,hp⟩ := ih
    exact ⟨P.germ he,hp⟩

theorem Program.reads (h : Program K X L S Y U σ g) : ReadsDivisors X.chart Y.chart g σ :=
  h.path.choose.reads

end Hilbert16.Insertion
