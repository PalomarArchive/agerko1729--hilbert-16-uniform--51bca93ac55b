module

public import Hilbert16.Flags.LocalReading

@[expose] public section

/-! Signed normalization and independence from the chosen expansion recipe. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} (ξ : C.box.Y → Y)

lemma point_character (e : Exponent (C.n+1)) (w : C.box.X × C.box.Y) :
    Generated.character (fun j (t : Point C.n Y) => t.1 (down le_rfl j)) (.ofAdd e)
      (C.pointAt ξ w) = C.weights.monomial e w := by
  change Complex.exp (-∑ j, ofLex e j • (C.weights.Z j.rev.rev w : ℂ)) = _
  simp [Scales.monomial,Scales.charge,Finset.sum_apply,Complex.real_smul]

namespace SliceMap
variable {C} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (S : C.SliceMap Y) {D E : Tree C.n Y (C.n+1)} {g f : C.box.Scalar}

omit [IsScalarTower ℝ ℂ Y] in
theorem atom (e : Exponent (C.n+1)) {a : Y → ℂ} {b : C.box.Y → ℝ}
    (ha : AnalyticAt ℂ a (S.lift C.box.b)) (he : ∀ᶠ y in 𝓝 C.box.b, a (S.lift y) = b y) :
    S.Represents (Tree.atom le_rfl e a) (C.weights.monomial e * (b ∘ Prod.snd)) := by
  let J := {y | AnalyticAt ℂ a (S.lift y)}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt
  have hu : AnalyticOnNhd ℂ a (S.lift '' J) := fun _ ⟨_,hy,hx⟩ => hx ▸ hy
  refine ⟨⟨J,hj,certified_atom _ _ hu,Eventually.of_forall fun _ => holo_atom e hu⟩,?_⟩
  have hv : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) :=
    Box.tendsto_nearby tendsto_snd (Eventually.of_forall fun _ => continuousAt_snd)
  filter_upwards [hv.eventually he] with w he
  rw [Tree.atom_root,Tree.atomFn,C.point_character]
  change _ * a (S.lift w.2) = _
  rw [he,Pi.mul_apply,Complex.ofReal_mul]
  rfl

omit [IsScalarTower ℝ ℂ Y] in
theorem scalar (e : Exponent (C.n+1)) (c : ℝ) :
    S.Represents (Tree.atom le_rfl e (fun _ => (c:ℂ))) (fun w => C.weights.monomial e w * c) :=
  S.atom e (b := fun _ => c) analyticAt_const (Eventually.of_forall fun _ => rfl)

theorem series_scalar (e : Exponent (C.n+1)) (c : ℝ) :
    (S.scalar e c).series = Series.single e (AnalyticGerm.of (fun _ => (c:ℂ)) analyticAt_const) := by
  let R := (S.scalar e c).reading.choose_spec
  have ha : AnalyticOnNhd ℂ (fun _ : Y => (c:ℂ)) (S.lift '' (S.scalar e c).reading.choose) :=
    fun _ _ => analyticAt_const
  rw [(S.scalar e c).series_formal R.tree.legal R.analytic R.mem,Tree.formal_atom _ _ _ ha,
    Read.slice_eq R.analytic R.mem ha]
  rfl

variable {S}

lemma Represents.series_congr (h : S.Represents D g) (h' : S.Represents D f) : h.series = h'.series := by
  let R := h.reading.choose_spec
  rw [h.series_formal R.tree.legal R.analytic R.mem,h'.series_formal R.tree.legal R.analytic R.mem]

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.neg (h : S.Represents D g) :
    S.Represents ((Tree.atom le_rfl 0 (fun _ => ((-1:ℝ):ℂ))).product D) (-g) := by
  refine ((S.scalar 0 (-1)).mul h).congr ?_
  exact Eventually.of_forall fun w => by simp

theorem Represents.series_neg (h : S.Represents D g) : h.neg.series = -h.series := by
  rw [h.neg.series_congr ((S.scalar 0 (-1)).mul h),(S.scalar 0 (-1)).series_mul h,series_scalar]
  refine Series.ext fun e => ?_
  rw [Series.coeff_single_mul,sub_zero,Series.coeff_neg]
  have he : AnalyticGerm.of (a := C.box.b) (𝕜 := ℝ) (fun _ => ((-1:ℝ):ℂ)) analyticAt_const = -1 := by
    simp only [Complex.ofReal_neg,Complex.ofReal_one]
    rfl
  rw [he,neg_one_mul]

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.normalize (h : S.Represents D g) (e : Exponent (C.n+1)) :
    S.Represents ((Tree.atom le_rfl (-e) (fun _ => ((1:ℝ):ℂ))).product D) (C.weights.normalize e g) := by
  refine ((S.scalar (-e) 1).mul h).congr ?_
  filter_upwards [] with w
  simp [Scales.normalize,Scales.monomial,Scales.charge_neg,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem Represents.series_normalize (h : S.Represents D g) (e : Exponent (C.n+1)) :
    (h.normalize e).series = h.series.shift e := by
  rw [(h.normalize e).series_congr ((S.scalar (-e) 1).mul h),(S.scalar (-e) 1).series_mul h,series_scalar]
  rfl

theorem Represents.series_eq (h : S.Represents D g) (h' : S.Represents E f) :
    h.series = h'.series ↔ g =ᶠ[C.box.nearby] f := by
  have he := (h.add h'.neg).zero_iff
  rw [h.series_add h'.neg,h'.series_neg,← sub_eq_add_neg,sub_eq_zero] at he
  rw [he]
  simp only [EventuallyEq,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,← sub_eq_add_neg,sub_eq_zero]

end SliceMap
end Hilbert16.Elimination.Flagged
