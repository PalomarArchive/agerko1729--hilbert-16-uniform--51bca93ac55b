module

public import Hilbert16.Interior.SectorReading

@[expose] public section

/-! # Unbounded prefactors on the nonzero charges -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

def Shift (a : Filter (Point n Y)) (V : Point n Y → ℂ) (hq : q ≤ n+1) :=
  ∃ W,P.Produces W hq ∧ W =ᶠ[a] V

variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma Track.shift (h : P.Track a V hq g) : P.Shift a V hq :=
  ⟨_,h.choose_spec.1.produces,h.choose_spec.2⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Shift.congr (h : P.Shift a V hq) (he : V =ᶠ[a] W) : P.Shift a W hq :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.trans he⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Shift.mul (h : P.Shift a V hq) (he : P.Shift a W hq) : P.Shift a (V*W) hq :=
  ⟨_,h.choose_spec.1.mul he.choose_spec.1,h.choose_spec.2.mul he.choose_spec.2⟩

lemma Shift.pow (h : P.Shift a V hq) (j : ℕ) : P.Shift a (V^j) hq := by
  induction j with
  | zero => rw [pow_zero]; exact (P.ordinary (g:=fun _ => 1) (fun _ _ => analyticAt_const) _).track.shift
  | succ j ih => rw [pow_succ]; exact ih.mul h

namespace Gauge
variable [l.NeBot] {D : Pivots L r} {U : L.View bg J r} (G : Gauge D U) {s : ℝ} (hb : D.Book P s)
include hb

theorem Q_shift : P.Shift G.air G.Q r.isLt.le := by
  have hu := (P.produces_read (hb.primary U) (U.scale (Pivots.proper_view U) D.high le_rfl)).supports
    (o:=False) (g:=fun _ => 0) id
  have hv : P.Shift G.air (fun w => w.1 r) r.isLt.le := ⟨_,(hu.lower U.nonzero).produces,.rfl⟩
  exact ((G.outer_normal hb).track.shift.mul hv).congr (G.flight.plane.mono fun _ hw => div_mul_cancel₀ _ hw.hi_ne)

theorem inv_shift : P.Shift G.air (fun w => (G.slow s w)⁻¹) r.isLt.le := by
  let W := liftWeight (Y:=Y) r ((-s) • D.gap)
  let A := fun y => Complex.exp ((s:ℂ)*D.level bg y)
  have ha : AnalyticOnNhd ℂ A J := fun _ hy => (analyticAt_const.mul (D.log_hol (fun _ _ => U.analytic _) _ hy)).cexp
  have hi := (G.unit_normal hb).track (a:=G.air) |>.map (F:=Inv.inv) (fun _ _ => analyticAt_id.inv (Complex.exp_ne_zero _))
  have hv : P.Shift G.air W r.isLt.le := ⟨_,P.low_exp _ _,.rfl⟩
  refine ((hv.mul (P.ordinary ha _).track.shift).mul hi.shift).congr ?_
  filter_upwards [G.flight.weight s] with w hw
  have he : W w = Complex.exp ((s:ℂ)*linear D.gap w) := by
    unfold W liftWeight
    rw [Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      have hu := D.first.choose_spec
      have hz := hu.2.1.2 j (hu.1.trans_le (le_of_not_gt fun h => hj (Finset.mem_Iio.mpr h)))
      simp [hz])]
    change Complex.exp (-linear ((-s) • D.gap) w) = _
    rw [linear_smul,Complex.ofReal_neg,neg_mul,neg_neg]
  rw [hw,mul_inv_rev,Pivots.ratio,neg_mul,Complex.exp_neg,inv_inv]
  simp only [Pi.mul_apply,comp_apply,he,A,← Complex.exp_add,Pivots.height,mul_add]
  exact mul_comm _ _

theorem prefactor_shift (j k : ℕ) :
    P.Shift G.air (fun w => (G.Q w/G.slow s w^k)^j) r.isLt.le := by
  refine (((G.Q_shift hb).mul ((G.inv_shift hb).pow k)).pow j).congr (.of_forall fun w => ?_)
  simp only [Pi.pow_apply,Pi.mul_apply,inv_pow,div_eq_mul_inv]

end Gauge
end Canvas
end Hilbert16.Flags.Layout
