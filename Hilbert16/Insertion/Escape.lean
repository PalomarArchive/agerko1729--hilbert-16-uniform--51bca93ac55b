module

public import Hilbert16.Insertion.Compose
public import Hilbert16.Insertion.Dominant

@[expose] public section

/-!
# The dominant lift over a visible centre (§8.89, step 6a)

The two widths become monomials on the same chart. The
ratio at the anchors then controls the entire slice. No
absolute comparison of either width with its anchor value
is needed.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {L : HitFloor} {hw : L.Visible S.w} {D : Chart} {P : Language}
  (I : P.Image S) (T : Insert I.D.box ((S.floor hw).pull I.R.inc.tendsto_atTop) D)

theorem relative (h : I.chart.Escapes) (hm : D.Monomial (I.chart.width ∘ T.old)) :
    Tendsto (fun t => I.chart.width (T.old (D.box.slice t)) / T.width (D.box.slice t)) D.box.slices (𝓝 0) := by
  have ha := h.relative.abs.comp T.inc.tendsto_atTop
  rw [abs_zero] at ha
  have ht : Tendsto (fun i => (I.chart.width ∘ T.old) (D.box.atHit i) / T.width (D.box.atHit i)^1)
      atTop (𝓝 0) := by
    refine ha.congr' ?_
    filter_upwards [T.hit] with i hi
    simp only [comp_apply,pow_one,hi.1,hi.2,CentreImage.widths,CentreImage.heights,abs_div,
      abs_of_pos (I.chart.width_pos _),I.index]
    rfl
  simpa only [comp_apply,pow_one] using hm.small_ratio T.mono 1 ht

theorem escape_mass (h : I.chart.Escapes) (hm : D.Monomial (I.chart.width ∘ T.old)) :
    Estimate (T.prepend I.R) S.C.H (2*m.factorial) := by
  have ht := (I.chart.converges.comp T.large).mul ((relative I T h hm).pow (2*m.factorial))
  rw [zero_pow (by positivity),mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  let z := D.box.slice t
  let p := T.old z
  change I.chart.unit p * (I.chart.width p / T.width z)^(2*m.factorial) =
    S.C.H (I.R.map p) / T.width z^(2*m.factorial)
  rw [← I.chart.identity,I.forward,div_pow,div_mul_div_cancel₀ (pow_ne_zero _ (I.chart.width_pos _).ne')]

theorem escape_reference (h : I.chart.Escapes) (hd : Admits I.D) : Nonempty (Reference S hw) := by
  obtain ⟨E,U,hU⟩ := hd ((S.floor hw).pull I.R.inc.tendsto_atTop)
  obtain ⟨a,ha⟩ := I.width
  have hm : E.Monomial (I.chart.width ∘ U.old) := by rw [ha]; exact hU a
  exact reference ⟨E,_,escape_mass I U h hm⟩

end Hilbert16.Insertion
