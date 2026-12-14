module

public import Hilbert16.Insertion.First.Solve
public import Hilbert16.Insertion.ParameterRecord

@[expose] public section

/-! Activate the bounded pivot divided by a direct monomial.
Only one real ordinary parameter is adjoined. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace OuterSolve
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : A.Contacts F m)

variable (d : K.Differential) (w : K.WidthRules) (u : K.Parameters)
    (hf : F ∈ K.algebra X.chart) {a : Exponent X.chart.n} (ha : 0 < a)

include d w in
theorem weight_roots (ha : 0 < a) : BoundedRoots X.box.ranges (X.chart.W.monomial a) := by
  intro n hn
  let b := Scales.fraction a n
  have hp := Scales.fraction_pos ha hn
  refine ⟨X.chart.W.monomial b,funext fun z => fraction_power X.chart.W a hn z,?_⟩
  exact d.core w (.intro X.graph X.good (K.weight X.good b)) (bounded_of_limit (X.chart.W.small hp _))

include d w u hf ha in
set_option maxHeartbeats 900000 in
theorem bounded {M : ℝ}
    (hr : ∃ᶠ i in atTop, |pivot C (X.box.atHit i) / X.chart.W.monomial a (X.box.atHit i)| ≤ M) :
    ∃ S : OuterSolve X C, S.Bounded a := by
  let r := fun i => pivot C (X.box.atHit i) / X.chart.W.monomial a (X.box.atHit i)
  have hm : ∃ᶠ i in atTop, r i ∈ Icc (-M) M := hr.mono fun _ hi => abs_le.mp hi
  obtain ⟨y,_,τ,ht,hv⟩ := isCompact_Icc.tendsto_subseq' hm
  let P : Parameter := ⟨τ,ht,r ∘ τ,y,hv⟩
  have hy : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / X.graph.W.monomial a (X.box.atHit (P.σ i)) :=
    Eventually.of_forall fun i => congrArg (· / _) (read_pivot C (τ i))
  obtain ⟨V,hg,hz,hp⟩ := P.solve_full X.graph a C w u X.good hf ha hy
  let Y := Vertex.of hg
  have he : AffineCore Y.box.ranges V.project :=
    .projection (X := X) (Y := Y) d w hp V.goes (.id ℝ _) (fun _ => rfl)
  have hh := w.slope (GraphRules.Signed.pivot C (.intro X.graph X.good hf))
    (bounded_of_limit (A.root_contact C).base)
  let S : OuterSolve X C := {
    Y := Y, τ := P.σ, inc := P.inc
    project := V.project, hit := V.hit, goes := V.goes, affine := he, dim := V.rank_eq
    first := ContinuousLinearMap.id ℝ _, surj := surjective_id
    Extra := ℝ, ordinary := ContinuousLinearEquiv.refl ℝ _
    unpack := by
      intro z
      change (A.unpack (A.put (P.lower A z,V.Z.box.root (z,0)))).1 = _
      rw [A.injective (A.put_unpack (A.put _))]
      rfl
    width := V.width, pos := V.positive, small := V.small
    roots := (weight_roots d w ha).along he V.goes
    joint := (JointFactor.weight (D := Y.chart) a).congr ((V.mono a).filter_mono Y.box.ranges_le_nearby)
    shift := 0, coord := .id ℝ ℝ
    value := (eventually_bind.mpr V.same).mono fun z hz =>
      hz.trans ((V.height_eq z).trans (congrArg (V.width z * ·) (zero_add _).symm))
    controls := fun hv => V.inverse_bound (w.tame X.graph X.good) hh hv
    record := by
      intro L T hc _
      apply (V.program u X.good hg hz T hc).after P.inc
      rintro _ (rfl | ht)
      · exact (Calculated.weight (D := Y.chart) a ha.le).germ (V.mono a)
      exact .input ht }
  exact ⟨S,rfl,rfl,bijective_id,bijective_id⟩

end OuterSolve
end Hilbert16.Insertion
