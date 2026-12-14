module

public import Hilbert16.Flags.Intrinsic.Valid

@[expose] public section

/-! The real seam protocol supplies the graph elimination rules.
Width and parameter extension need no additional analytic input. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Protocol
open Flags Elimination
variable (F : Protocol)

def rules : GraphRules where
  algebra C := C.generated.full
  good := F.Good
  ordinary G _ _ hg := G.chart.generates.read hg
  subseq G h σ hs := ⟨h.sub σ hs,Chart.generated_sub (C:=G.chart) σ hs⟩
  analytic _ _ _ hf := (Box.GermRing.analytic hf).filter_mono (Box.ranges_le_nearby _)
  jet _ _ _ hf k v := Box.GermRing.jet hf k v
  normalize _ h _ hf e := h.carries.recording.normalize hf e
  order _ h _ hf := Reports.order (Replays.report h.replay) hf
  lower G h _ hf A m C := by
    have hk := Box.GermRing.jet hf (m-1) A.dir
    have k := A.root_contact C
    obtain ⟨H,v⟩ := G.restricts k
    exact ⟨H,h.restrict v k hk,v.center,v.push,fun _ hf => v.pull k hk hf⟩

theorem differential : F.rules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (Box.GermRing.partials hf v)
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (Good.inverse hg hf hs)

theorem parameters : F.rules.Parameters :=
  fun G hg P => ⟨Good.parameter hg P,fun _ hf => P.generated G hf⟩

theorem widthRules : F.rules.WidthRules where
  tame _ h := Good.tame h
  germ hf he := Box.GermRing.congr hf he
  slope := by
    intro B f h hb
    cases h with
    | intro G hg hf => exact Good.slope hg hf hb
  insert _ h _ P := ⟨Good.width h P,P.generated_width (Good.carries h),fun _ hf => P.generated hf⟩

end Hilbert16.Insertion.StateGraph.Protocol
