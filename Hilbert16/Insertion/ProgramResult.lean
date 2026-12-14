module

public import Hilbert16.Insertion.ProgramLift

@[expose] public section

/-! Visible returns with explicit formulas and their ambient systems.
The same coordinate map works at every floor seeing the field. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box Flags
variable {K : GraphRules} (X : Vertex K) (F : X.box.Scalar)

structure Result where
  Y : Vertex K
  R : X.box.Change Y.box
  valid : K.conditioned.records.Valid X.chart Y.chart R F
  mono : Y.chart.Monomial (F ∘ R.map)
  program : ∀ L : HitFloor, L.Visible (X.chart.values F) → Program K X L {F} Y ∅ R.σ R.map

namespace Result
variable {X F}

theorem returns (T : X.Result F) : K.conditioned.records.Returns X.chart F :=
  ⟨T.Y.chart,T.R,T.valid,T.mono⟩

def stable (hm : X.chart.Monomial F) : X.Result F where
  Y := X
  R := Change.same X.box
  valid := K.conditioned.records.valid_sub X.chart F id strictMono_id
  mono := hm
  program L _ := Program.evaluate X L {F} ∅ (fun _ h => h.elim)

def of_sub {σ} {hs : StrictMono σ} (T : (X.sub σ hs).Result F) : X.Result F where
  Y := T.Y
  R := (Change.subseq X.box σ hs).compose T.R
  valid := ⟨(X.chart.compatible_sub σ hs).compose T.valid.1,fun L hv =>
    K.conditioned.records.compose _ _ _ _ _ _ (K.conditioned.records.sub X.chart σ hs L)
      (T.valid.2 _ (hv.pull hs.tendsto_atTop))⟩
  mono := T.mono
  program L hv := by
    have h := Program.append hs (Program.sub X L {F} σ hs) (T.program _ (hv.pull hs.tendsto_atTop))
    exact h

def extend {Y : Vertex K} {G M : Y.box.Scalar} (R : X.box.Change Y.box)
    (h : K.conditioned.records.Valid X.chart Y.chart R F)
    (hm : Y.chart.Monomial M) (hb : ∀ L : HitFloor, L.Moderate (Y.chart.values M))
    (he : (M*G) ∘ Y.box.slice =ᶠ[Y.box.slices] (F ∘ R.map) ∘ Y.box.slice)
    (hp : ∀ L : HitFloor, L.Visible (X.chart.values F) → Program K X L {F} Y {G} R.σ R.map)
    (T : Y.Result G) : X.Result F := by
  have ht {L : HitFloor} (hl : L.Visible (X.chart.values F)) :
      (L.pull R.inc.tendsto_atTop).Visible (Y.chart.values G) := by
    refine (hl.pull R.inc.tendsto_atTop).factor (hb _) ?_
    filter_upwards [R.hit,(tendsto_id.prodMk Y.box.hy).eventually he] with i hi he
    exact (congrArg F hi.symm).trans he.symm
  let S := T.R
  refine ⟨T.Y,R.compose S,⟨h.1.compose T.valid.1,fun L hl =>
    K.conditioned.records.compose _ _ _ _ _ _ (h.2 L hl) (T.valid.2 _ (ht hl))⟩,?_,
    fun L hl => by
      have h := Program.append R.inc (hp L hl) (T.program _ (ht hl))
      exact h⟩
  apply ((T.valid.1.pull hm).mul T.mono).congr
  filter_upwards [S.approach.eventually he,S.onSlice] with q he hs
  change M (S.map (T.Y.box.slice q)) * G (S.map (T.Y.box.slice q)) = F (R.map (S.map (T.Y.box.slice q)))
  rw [show S.map (T.Y.box.slice q) = _ from hs]
  exact he

def normalize (H : X.chart.W.First F) (ha : 0 ≤ H.order) (T : X.Result (X.chart.W.normalize H.order F)) :
    X.Result F := by
  let a := H.order
  refine extend (Y := X) (Change.same X.box) (K.conditioned.records.valid_sub X.chart F id strictMono_id)
    ⟨a,X.chart.basic a⟩ (Records.monomial_moderate ha)
    (Eventually.of_forall fun _ => mul_div_cancel₀ _ (X.chart.W.pos _ _).ne') ?_ T
  intro L hl
  have hm : L.Visible (X.chart.values (X.chart.W.monomial a)) :=
    hl.factor (Floor.moderate_of_limit (H.limit.self_of_nhds.comp X.box.hits))
      (Eventually.of_forall fun _ => (div_mul_cancel₀ _ (X.chart.W.pos _ _).ne').symm)
  have hf : Calculated X.chart L {F} F := .input rfl
  exact Program.evaluate _ _ _ _ (by rintro _ rfl; exact hf.normalize ha hm)

end Result
end Hilbert16.Insertion.Vertex
