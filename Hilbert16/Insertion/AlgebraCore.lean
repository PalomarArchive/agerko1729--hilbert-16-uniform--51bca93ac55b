module

public import Hilbert16.Insertion.CoreOps
public import Hilbert16.Insertion.RegularParameter

@[expose] public section

/-! Mixed jets of bounded members of a differential algebra. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {B : Chart} {K : GraphRules}

structure GraphRules.Differential (K : GraphRules) : Prop where
  partials : ∀ {B : Chart} {f}, K.Signed B f → ∀ v, K.Signed B (Scales.diff f v)
  inv : ∀ {B : Chart} {f}, K.Signed B f → B.box.Stable f → K.Signed B f⁻¹

theorem regular_differential : regularRules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg ((Scales.Regular.derivatives hf hg.1).regular v)
  inv := by
    intro B f h hx
    cases h with
    | intro G hg hf =>
      refine .intro G hg (Scales.Regular.inv (a := 0) hf G.scales_analytic ?_)
      rwa [Scales.normalize_zero]

theorem partial_bounded {B : Box} {f : B.Scalar} (h : BoundedSlope B.ranges f) (v : B.X × B.Y) :
    B.BoundedValues (Scales.diff f v) := by
  obtain ⟨M,_,hm⟩ := h.bound
  apply Box.bounded_slice (M := M*‖v‖)
  filter_upwards [(B.slice_limit _).eventually hm] with z hz
  exact ((fderiv ℝ f _).le_opNorm v).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private theorem sum_rate {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Finset I} {f : I → X → Y}
    {p : Filter X} {U : X → ℝ} {k : ℕ} (hu : Tendsto U p atTop)
    (h : ∀ i ∈ s, JetRate p U id 0 k 0 (f i)) : JetRate p U id 0 k 0 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact JetRate.const hu _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hu

theorem GraphRules.Differential.core (D : K.Differential) (W : K.WidthRules) {f : B.Scalar}
    (h : K.Signed B f) (hb : B.box.BoundedValues f) : Core B.box.ranges f := by
  apply Core.of_rates h.differentiated.analytic
  intro p hp U hu k
  induction k generalizing f with
  | zero =>
    obtain ⟨g,_,hg⟩ := h.differentiated.bounded hb
    exact Implicit.Rate.bounded hu ((hg.values.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  | succ k ih =>
    refine ⟨(ih h hb).value,(h.differentiated.analytic.filter_mono hp).mono
      fun _ haz => haz.eventually_analyticAt.mono fun _ h' => h'.differentiableAt,?_⟩
    rw [sub_zero]
    let X := B.box.X × B.box.Y
    let b := Module.finBasis ℝ X
    let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
    have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
      simp only [← map_smul,← map_sum,b.sum_repr]
    rw [he]
    exact sum_rate hu fun i _ => (ih (D.partials h _) (partial_bounded (W.slope h hb) _)).linear hu (a i)

end Hilbert16.Insertion
