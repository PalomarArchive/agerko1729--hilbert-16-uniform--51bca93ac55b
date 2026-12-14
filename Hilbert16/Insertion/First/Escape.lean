module

public import Hilbert16.Insertion.First.Inserted

@[expose] public section

/-! If the pivot does not vanish at the selected hits,
its absolute value defines a new independent width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace OuterSolve
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)

variable (d : K.Differential) (w : K.WidthRules)
    (hf : F ∈ K.algebra X.chart) (hb : Core X.box.ranges X.graph.state)
include d w hf hb

set_option maxHeartbeats 1200000 in
theorem escape (hn : ∀ᶠ i in atTop, pivot C (X.box.atHit i) ≠ 0) :
    ∃ S : OuterSolve X C, S.Escape := by
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have hp := K.jet X.graph X.good hf (m-1) A.dir
  let L : HitFloor := ⟨fun i => |pivot C (X.box.atHit i)|,hn.mono fun _ h => abs_pos.mpr h,
    by simpa only [comp_apply,abs_zero] using (ht.base.comp X.box.hits).abs⟩
  obtain ⟨P,ε,hε,hs⟩ := X.graph.select (pivot C ∘ X.box.atHit) L .rfl
  obtain ⟨V,hg,hz,_⟩ := w.solution_full X.good hp P ht.base hc hd' hε hs
  let Y := Vertex.of hg
  have he := V.embed_affine d w hg hz
  have hh := w.slope (.intro X.graph X.good hp) (bounded_of_limit ht.base)
  let S : OuterSolve X C := {
    Y := Y, τ := P.σ, inc := P.inc
    project := V.project, hit := V.hit, goes := V.goes, affine := he.post P.old
    dim := P.solved_rank A
    first := P.fst, surj := P.onto
    Extra := P.T.add.Extra, ordinary := ContinuousLinearEquiv.refl ℝ _
    unpack := by
      intro z
      change (A.unpack (A.put (P.lower A z,V.C.box.root (z,0)))).1 = _
      rw [A.injective (A.put_unpack (A.put _))]
      rfl
    width := V.width
    pos := fun _ => Real.exp_pos _
    small := (P.width_small (Reexpansion.time L)).comp (ZeroGraph.goes V.C)
    roots := (P.width_roots hb).along he (ZeroGraph.goes V.C)
    joint := V.width_joint w hg hz
    shift := V.ε, coord := 0
    value := by
      filter_upwards [eventually_bind.mpr V.same] with z h
      change pivot C (V.project z) = V.width z * (V.ε+0)
      rw [add_zero,mul_comm]
      exact h
    controls := by
      intro J hj
      refine V.controls (w.tame X.graph X.good) hh Y.box.hits ?_
      exact ((Floor.visible_of_limit tendsto_const_nhds V.sign).mul hj).congr
        ((Y.box.hits.eventually V.same).mono fun _ h => h.self_of_nhds.symm)
    record := fun hc hv => V.program_width w hg hz hc hv }
  exact ⟨S,V.sign,rfl,V.width_hit⟩

end OuterSolve
end Hilbert16.Insertion
