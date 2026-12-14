module

public import Hilbert16.Flags.Intrinsic.SolveFull

@[expose] public section

/-! A field with a finite limit may replace an ordinary coordinate
by the regular scalar equation t-f=0. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box.GermRing
variable {B : Box} {α : Type} {D : System α} {G : StateGraph D B}
  (P : Parameter) (u : B.Scalar)

def Parameter.residual := (P.value B : (P.box B).Scalar) - u ∘ P.old B

include G in
lemma Parameter.residual_diff (ha : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x) :
    Scales.diff (P.residual u) (0,0,1) =ᶠ[(P.box B).nearby] 1 := by
  filter_upwards [(P.cover G).ambient.eventually ha] with x hx
  have ht := (P.value B).hasFDerivAt.sub (hx.differentiableAt.hasFDerivAt.comp x (P.old B).hasFDerivAt)
  rw [Scales.diff,Parameter.residual,ht.fderiv]
  change 1 - fderiv ℝ u (P.old B x) 0 = 1
  simp

lemma Parameter.pivot (ht : Tendsto u B.ranges (𝓝 P.c)) (ha : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x) :
    G.RealPivot P (P.graph G) (P.residual u) u where
  free := rfl
  center := rfl
  state := .rfl
  limit := ht
  analytic := ha.filter_mono B.ranges_le_nearby
  zero := .of_forall fun _ => sub_self _
  base := by
    have h := (P.values B).sub (ht.comp (P.goes B))
    rw [sub_self] at h
    exact h
  simple := ⟨1,one_ne_zero,tendsto_const_nhds.congr' (((P.residual_diff (G:=G) u ha).filter_mono (P.box B).ranges_le_nearby).symm)⟩

namespace StateGraph.Recipe
variable {u P} {R : B.GermRing} {S : (P.box B).GermRing} (F : Recipe)

theorem solve_one (hs : F.valid (P.graph G) S) (hR : ∀ f ∈ R.full,f ∘ P.old B ∈ S.full)
    (hu : u ∈ R.full) (ht : Tendsto u B.ranges (𝓝 P.c)) :
    ∃ T,F.valid G T ∧ R.full ≤ T.full ∧ ∀ f ∈ S.full,f ∘ P.sectionAt u ∈ T.full := by
  have hp := P.pivot (G:=G) u ht (Box.GermRing.analytic hu)
  have hk : P.residual u ∈ S.full := S.full.sub_mem (F.read hs analyticAt_snd) (hR _ hu)
  obtain ⟨T,hT,h⟩ := F.solve hp hs hk
  have he : 1 * Scales.diff (P.residual u) (0,0,1) =ᶠ[(P.box B).nearby] 1 := by
    rw [one_mul]
    exact P.residual_diff (G:=G) u (Box.GermRing.analytic hu)
  have hb : ∀ f ∈ S.full,f ∘ P.sectionAt u ∈ T.full :=
    fun _ hf => hp.pull_full hk S.full.one_mem he h hf
  exact ⟨T,hT,fun _ hf => hb _ (hR _ hf),hb⟩

end StateGraph.Recipe
end Hilbert16.Insertion
