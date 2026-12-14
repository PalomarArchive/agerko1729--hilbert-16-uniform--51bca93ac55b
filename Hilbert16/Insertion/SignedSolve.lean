module

public import Hilbert16.Insertion.SignedWidth
public import Hilbert16.Insertion.SimpleRoot

@[expose] public section

/-! The signed algebra pulls back through the regular promotion. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules.WidthRules
open Elimination Box Reexpansion
variable {K : GraphRules} (W : K.WidthRules) {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  (hg : K.good G) {F : B.Scalar} (hf : F ∈ K.algebra G.chart)
  {A : B.Axis} {c : ℝ} {L : HitFloor} (P : GraphLift G (clock L))
include W hg hf

theorem solution_full (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) :
    ∃ V : GraphSolution P A F, K.good V.H ∧ K.Section P.graph V.H V.C ∧
      K.Pull G.chart V.H.chart V.change := by
  let H := P.axis A
  let Y := P.variableTarget F ε
  have ha := K.analytic G hg hf
  have hG := W.tame G hg
  have hY : Tendsto Y P.box.ranges (𝓝 0) := by
    have he := (hz.comp P.goes).sub ((P.width_small (time L)).const_mul ε)
    rw [mul_zero,sub_zero] at he
    exact he
  have hZ : Tendsto (vertical (H.field Y) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 c) := by
    have ht : Tendsto (fun z : ((P.box.X × H.E) × ℝ) => (P.lower A z.1,z.2))
        (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
      ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
    have hu := H.first_small (P.smooth_width.mono fun _ h => h.differentiableAt) (P.slope hG (time L))
    have he := (hd.comp ht).sub (hu.const_mul ε)
    rw [mul_zero,sub_zero] at he
    exact he.congr' ((P.target_first A ha ε).mono fun _ he => he.symm)
  obtain ⟨C⟩ := P.regular_target A hG ε hc ha hd (hz.comp A.put_limit)
  obtain ⟨he,_,hr⟩ := W.insert G hg L P
  have hnz := hc
  obtain ⟨J,hJ,hc,hx,hh,hp⟩ := W.simple_graph he (W.target hg hf P ε) C hY hc hZ
  have hj : ∀ᶠ i in atTop, Y (P.box.atHit i) = 0 := by
    filter_upwards [P.insert.hit,hv] with i hi he
    exact sub_eq_zero.mpr ((congrArg F hi.1).trans (he.trans (congrArg (ε * ·) hi.2.symm)))
  let V : GraphSolution P A F := ⟨ε,hε,hj,C,J,hc,hx,eventually_bind.mp hh⟩
  exact ⟨V,hJ,⟨ZeroGraph.root C hY hnz hZ,hp⟩,
    fun {_} hk => Signed.intro J hJ (hp _ (hr _ hk.mem))⟩

theorem solution (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c))
    {ε : ℝ} (hε : ε ≠ 0) (hv : ∀ᶠ i in atTop, F (B.atHit (P.σ i)) = ε * L.r (P.σ i)) :
    ∃ V : GraphSolution P A F, K.good V.H ∧ K.Pull G.chart V.H.chart V.change := by
  obtain ⟨V,hJ,_,ht⟩ := W.solution_full hg hf P hz hc hd hε hv
  exact ⟨V,hJ,ht⟩

omit hg hf in
theorem simple (B : Chart) (F : B.Scalar) (h : (K.language Conditioned.records).normal B F) (A : B.box.Axis)
    (ht : ∃ g, B.box.Limits F g ∧ A.Order g 1) (hn : ∀ᶠ i in atTop, B.values F i ≠ 0)
    (hz : Tendsto (B.values F) atTop (𝓝 0)) :
    ∃ C : A.Simple F, Nonempty ((K.language Conditioned.records).SimpleLift C) := by
  cases h with
  | @intro α D B G hg F hf =>
    obtain ⟨g,hl,ho⟩ := ht
    have hv : Tendsto F G.chart.box.ranges (𝓝 0) := by
      have he := tendsto_nhds_unique (hl.values.comp G.chart.box.hits) hz
      exact he ▸ hl.values
    let L : HitFloor := ⟨fun i => |G.chart.values F i|,hn.mono fun _ hi => abs_pos.mpr hi,by simpa using hz.abs⟩
    obtain ⟨P,ε,hε,hs⟩ := G.select (G.chart.values F) L .rfl
    obtain ⟨V,_,hk⟩ := W.solution hg hf P hv (ho.data hl).1 (A.vertical_limit hl 1) hε hs
    have hV := V.valid (W.tame G hg) (W.slope (Signed.intro G hg hf) (Box.bounded_of_limit hv))
    obtain ⟨C⟩ := ho.simple hl
    exact ⟨C,⟨V.simpleLift C _ (fun U hu => ⟨hV.2 U hu,hk⟩)⟩⟩

end Hilbert16.Insertion.GraphRules.WidthRules
