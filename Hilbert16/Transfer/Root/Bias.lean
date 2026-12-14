module

public import Hilbert16.Transfer.Root.Action
public import Hilbert16.Transfer.Root.Weight

@[expose] public section

/-! Ordinary holomorphy of the linearizing coordinate
and boundedness of the drift correction. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def pie (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) (k : Role) (z : ℂ) :=
  let q₀ := q x.2.2
  let Q₀ := Q x.2.2
  let w := home x.2.2 out
  (F.scene.rows k out).read e (κ-k.offset) w (Scene.coord out U.s q₀ Q₀)
    (Scene.args out U.s (background x) q₀ Q₀ w z)

def boundG (F : Source U p f) := 2*((F.scene.rows .integral true).B + (F.scene.rows .integral false).B) +
  2*(F.scene.rows .log false).B*(50+1/U.s)

lemma spot_eq (F : Source U p f) (out : Bool) (z : ℂ) : spot F e κ x out z = pie F e κ x out .value z := by
  unfold spot Scene.pick
  simp only [Role.offset,pow_zero,one_mul]
  rfl

lemma bias_eq (F : Source U p f) (out : Bool) : bias F e κ x out = pie F e κ x out .integral 0 +
    pie F e κ x false .log 0 * (Scene.ratio U.s (q x.2.2) (Q x.2.2) * diff (q x.2.2) (home x.2.2 out)) := by
  unfold bias Scene.drift Scene.pick
  simp only [Role.offset,pow_zero,one_mul,pow_one]
  change _ + (Scene.ratio U.s (q x.2.2) (Q x.2.2) * pie F e κ x false .log 0) * diff _ _ = _
  rw [mul_comm (Scene.ratio _ _ _) (pie _ _ _ _ _ _ _),mul_assoc]; rfl

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

lemma pie_hol (out : Bool) (k : Role) (hz : ‖z‖ < 2) : AnalyticAt ℂ (pie F e κ x out k) z := by
  let w := home x.2.2 out
  let args := Scene.args out U.s (background x) (q x.2.2) (Q x.2.2) w
  have ha : AnalyticAt ℂ args z := analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hr := (H.point_home out (z:=0) (by simp)).toRange.side
  have hh (i) := (F.scene.rows k out).hol e i (w,args z) ⟨hr,H.args out hz⟩
  unfold pie Transfer.Sector.Row.read Transfer.Gevrey.truncate Transfer.Gevrey.sum
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_const.mul
    ((hh i).comp_of_eq (analyticAt_const.prod ha) rfl))

lemma spot_hol (out : Bool) (hz : ‖z‖ < 2) : AnalyticAt ℂ (spot F e κ x out) z := by
  rw [funext (spot_eq F out)]
  exact H.pie_hol out .value hz

lemma bounded (out : Bool) (k : Role) (hz : ‖z‖ < 2) :
    ‖pie F e κ x out k z‖ ≤ 2*(F.scene.rows k out).B :=
  (F.scene.rows k out).read_bound (H.track.envelope U.pos U.small out
    ((sub_le_self _ (Nat.cast_nonneg k.offset)).trans H.last))
    (H.point_home out (z:=0) (by simp)).toRange.side (H.args out hz)

theorem bias_le (out : Bool) : ‖bias F e κ x out‖ ≤ boundG F := by
  rw [bias_eq,boundG]
  refine (norm_add_le _ _).trans (add_le_add ((H.bounded out .integral (by simp)).trans ?_) ?_)
  · cases out <;> linarith [(F.scene.rows .integral true).pos,(F.scene.rows .integral false).pos]
  rw [norm_mul]
  exact mul_le_mul (H.bounded false .log (by simp)) (H.track.residue_weight U.pos U.small out) (norm_nonneg _)
    (mul_nonneg (by norm_num) (F.scene.rows .log false).pos.le)

end Regular
end Hilbert16.Interior.Contour
