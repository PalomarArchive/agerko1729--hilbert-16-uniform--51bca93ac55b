module

public import Hilbert16.Transfer.Matched.Row
public import Hilbert16.Transfer.Root.Expansion

@[expose] public section

/-! The matched additive root readout and its ordinary centre. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def mpie (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) (k : Role) (z : ℂ) :=
  let q₀ := q x.2.2
  let Q₀ := Q x.2.2
  let w := home x.2.2 out
  (F.scene.rows k out).mread out e κ k.offset w (Scene.coord out U.s q₀ Q₀)
    (Scene.args out U.s (background x) q₀ Q₀ w z)

def mspot (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) := mpie F e κ x out .value
def mbias (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input P n) (out : Bool) :=
  mpie F e κ x out .integral 0 + mpie F e κ x false .log 0 *
    (Scene.ratio U.s (q x.2.2) (Q x.2.2) * diff (q x.2.2) (home x.2.2 out))

def cpie (F : Source U p f) (e : Bool) (q : Option ℂ) (y : Phase P (Amps n)) (out : Bool) (k : Role) (z : ℂ) :=
  (F.scene.rows k out).cread out e q (y,0,1,z)

def cspot (F : Source U p f) (e : Bool) (q : Option ℂ) (y : Phase P (Amps n)) (out : Bool) := cpie F e q y out .value
def cbias (F : Source U p f) (e : Bool) (q : Option ℂ) (y : Phase P (Amps n)) (out : Bool) := cpie F e q y out .integral 0

def mloadG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) :=
  Complex.exp (mbias F e κ x up-mbias F e κ x (!up))*mspot F e κ x (!up) (a/(F.D.r:ℂ))
def mcoeffG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*Transfer.Sector.LogCircle.integral (Transfer.Sector.LogCircle.term
    (mspot F e κ x up) (mloadG F up e κ x a) j)
def mtrG (F : Source U p f) (up e : Bool) (κ : ℝ) (x : Input P n) (a : ℂ) (k : ℕ) :=
  ∑ j∈Finset.range (k+1),Complex.exp (-L x.2.2)^j * mcoeffG F up e κ x a j
def cloadG (F : Source U p f) (up e : Bool) (q : Option ℂ) (y : Phase P (Amps n)) (a : ℂ) :=
  Complex.exp (cbias F e q y up-cbias F e q y (!up))*cspot F e q y (!up) (a/(F.D.r:ℂ))
def ccoeffG (F : Source U p f) (up e : Bool) (q : Option ℂ) (y : Phase P (Amps n)) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*Transfer.Sector.LogCircle.integral (Transfer.Sector.LogCircle.term
    (cspot F e q y up) (cloadG F up e q y a) j)

lemma Admissible.home_scale (h : Admissible e C v) (hk : κ ≤ 2*‖Q v‖) : κ ≤ 4*‖home v true‖ := by
  change κ ≤ 4*‖loc (q v) (δ v) (Q v)‖
  linarith [h.end_node.bounds.1,h.total_pos]

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

theorem mpie_hol (out : Bool) (k : Role) (hz : ‖z‖ < 2) : AnalyticAt ℂ (mpie F e κ x out k) z := by
  let w := home x.2.2 out
  let args := Scene.args out U.s (background x) (q x.2.2) (Q x.2.2) w
  have ha : AnalyticAt ℂ args z := analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  exact ((F.scene.rows k out).mread_hol out (open_box F.scene.openJ)
    (H.point_home out (z:=0) (by simp)).toRange.side (H.args out hz)).comp_of_eq ha rfl

theorem match_pie (out : Bool) (k : Role) (hk : 8 ≤ (F.scene.rows k true).pitch*κ) (hz : ‖z‖ < 2) :
    ‖mpie F e κ x out k z-pie F e κ x out k z‖ ≤ (F.scene.rows k true).err κ := by
  cases out
  · rw [show mpie F e κ x false k z=pie F e κ x false k z from rfl,sub_self,norm_zero]
    exact ((F.scene.rows k true).err_pos κ).le
  exact (F.scene.rows k true).match_read true (H.track.envelope U.pos U.small true
    ((sub_le_self _ (Nat.cast_nonneg k.offset)).trans H.last))
    (H.point_home true (z:=0) (by simp)).toRange.side (H.args true hz) (fun _ => ⟨rfl,H.track.home_scale H.last⟩)
    (by cases k <;> simp [Role.offset]) hk

lemma match_bias (out : Bool) (hk : 8 ≤ (F.scene.rows .integral true).pitch*κ) :
    ‖mbias F e κ x out-bias F e κ x out‖ ≤ (F.scene.rows .integral true).err κ := by
  rw [mbias,bias_eq,show mpie F e κ x false .log 0=pie F e κ x false .log 0 from rfl,add_sub_add_right_eq_sub]
  exact H.match_pie out .integral hk (by simp)

end Regular
end Hilbert16.Interior.Contour

