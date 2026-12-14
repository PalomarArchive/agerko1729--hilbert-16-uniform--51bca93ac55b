module

public import Hilbert16.Transfer.Matched.Root
public import Hilbert16.Transfer.Annulus.Expansion

@[expose] public section

/-! Charges of the matched annulus expansion, with their ordinary centres. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}
open Transfer.Sector.Annulus (Scene box)

def mterm (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (out : Bool) (j : ℕ) (z : ℂ) :=
  let v := x.2.2
  let w := home v out
  (w/Q v)^j * (F.scene.rows out j).mread out e κ 0 w (Transfer.Sector.Root.Scene.coord out U.G.s (q v) (Q v))
    (Scene.args out U.G.s (input x) (q v) (Q v) w z)
def cterm (F : Source U p f) (e : Bool) (q : Option ℂ) (y : Ordinary P m n) (out : Bool) (j : ℕ) (z : ℂ) :=
  (if out then 1 else 0 : ℂ)^j * (F.scene.rows out j).cread out e q
    ((y,0,1,z),if out then 0 else (q.getD 0)⁻¹,0)
def msolH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*Transfer.Sector.LogCircle.Series.solution (mterm F e κ x true) (mterm F e κ x false) (a/(F.D.r:ℂ)) j
def csolH (F : Source U p f) (e : Bool) (q : Option ℂ) (y : Ordinary P m n) (a : ℂ) (j : ℕ) :=
  (F.D.r:ℂ)*Transfer.Sector.LogCircle.Series.solution (cterm F e q y true) (cterm F e q y false) (a/(F.D.r:ℂ)) j
def mcoeffH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (a : ℂ) (j : ℕ) :=
  scalar U.G x.2.2^j * msolH F e κ x a j
def mtrH (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (a : ℂ) (k : ℕ) :=
  ∑ j∈Finset.range (k+1),Complex.exp (-U.G.s*L x.2.2)^j * mcoeffH F e κ x a j
def price (F : Source U p f) (j : ℕ) (κ : ℝ) := 2^j*(F.scene.rows true j).err κ
def total (F : Source U p f) (k : ℕ) (κ : ℝ) := ∑ j∈Finset.range (k+1),price F j κ

lemma price_pos (F : Source U p f) (j : ℕ) : 0 < price F j κ :=
  mul_pos (by positivity) ((F.scene.rows true j).err_pos κ)

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T
variable (out : Bool) (j : ℕ)

theorem mterm_hol (hz : ‖z‖ < 2) : AnalyticAt ℂ (mterm F e κ x out j) z := by
  let v := x.2.2
  let args := Scene.args out U.G.s (input x) (q v) (Q v) (home v out)
  have ha : AnalyticAt ℂ args z :=
    (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).prod analyticAt_const
  have ho : IsOpen (box F.J U.G) := (Transfer.Sector.Root.open_box F.scene.openJ).prod (isOpen_ball.prod isOpen_ball)
  exact analyticAt_const.mul (((F.scene.rows out j).mread_hol out ho
    (T.point_home out (z:=0) (by simp)).side (T.args out hz)).comp_of_eq ha rfl)

theorem match_term (hk : 8 ≤ (F.scene.rows true j).pitch*κ) (hz : ‖z‖ < 2) :
    ‖mterm F e κ x out j z-term F e κ x out j z‖ ≤ price F j κ := by
  cases out
  · simp only [mterm,Transfer.Sector.Row.mread,Bool.false_eq_true,↓reduceIte,sub_zero]
    change ‖term F e κ x false j z-term F e κ x false j z‖ ≤ _
    rw [sub_self,norm_zero]
    exact (price_pos F j).le
  have hu : ‖home x.2.2 true/Q x.2.2‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ T.track.total_pos]
    change ‖loc _ _ _‖ ≤ _; linarith [T.track.end_node.bounds.2,T.track.total_pos]
  have he := (F.scene.rows true j).match_read (u:=0) true (T.track.envelope U.G.pos U.G.small true
    ((sub_zero κ).le.trans T.last)) (T.point_home true (z:=0) (by simp)).side (T.args true hz)
    (fun _ => ⟨rfl,T.track.home_scale T.last⟩) zero_le_one hk
  rw [sub_zero] at he
  unfold mterm term price
  dsimp only
  rw [← mul_sub,norm_mul,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu j) he (norm_nonneg _) (by positivity)

lemma sharper (hz : ‖z‖ ≤ 1) : ‖term F e κ x out 0 z-z‖ ≤ 1/200 := by
  let M := U.mesh.law
  have hu : M.share*(2*M.priceK 0) ≤ 1/200 := by
    have := M.priceK_pos 0
    rw [Transfer.Sector.Annulus.Law.share,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have he := ((T.point_home out hz).deviation out).trans hu
  rw [← T.profile_eq out 0 hz] at he
  simpa [profile] using he

end Regular
end Hilbert16.Interior.Contour.Added

