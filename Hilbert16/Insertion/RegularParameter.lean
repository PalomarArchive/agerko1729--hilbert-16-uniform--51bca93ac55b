module

public import Hilbert16.Flags.RegularWidth
public import Hilbert16.Insertion.Recursive

@[expose] public section

/-! The convergent signed algebra admits independent ordinary inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box} (P : Parameter) (G : StateGraph D B)

theorem Parameter.regular_pull : G.W.Pull (P.graph G).W (P.old B) where
  ambient := Box.nearby_map (P.goes B) (Eventually.of_forall fun _ => (P.old B).continuous.continuousAt)
  ordinary := (P.graph G).W.read_ordinary analyticAt_fst
  scales i := Scales.forms_le_corrected ((P.graph G).W.scale_mem i)

theorem Parameter.regular (hg : G.Regular) : (P.graph G).Regular := by
  have hp := P.regular_pull G
  refine ⟨?_,hp.read G.scales_analytic (P.graph G).scales_analytic hg.2⟩
  intro i
  have hi := hp.ambient.eventually (hg.1 i).analytic
  refine ⟨hi.mono (fun _ h => h.comp ((P.old B).analyticAt _)),fun v => ?_⟩
  refine (hp.regular G.scales_analytic (P.graph G).scales_analytic ((hg.1 i).regular (P.old B v))).congr ?_
  filter_upwards [hi] with z hz
  exact congrArg (fun d : (P.box B).X × (P.box B).Y →L[ℝ] ℝ => d v)
    (hz.differentiableAt.hasFDerivAt.comp z (P.old B).hasFDerivAt).fderiv.symm

theorem regular_parameters : regularRules.Parameters :=
  fun G h P => ⟨P.regular G h,fun _ hf => (P.regular_pull G).regular G.scales_analytic (P.graph G).scales_analytic hf⟩

theorem StateGraph.exact_regular_one {G : StateGraph D B} (hg : G.Regular) {F : B.Scalar} (hf : G.W.Regular F)
    (hd : B.dim ≤ 1) : ¬ B.Isolated F :=
  GraphRules.exact_one regular_widthRules regular_parameters (GraphRules.Signed.intro G hg hf) hd

end Hilbert16.Insertion
