module

public import Hilbert16.Transfer.Annulus.Trace
public import Hilbert16.Transfer.Sector.TaylorLog

@[expose] public section

/-! Factoring out one exponential scale from both endpoint
readings of an annular transport. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}
open Transfer.Sector.Annulus (Scene box)

def scalar (G : Grid) (v : Site) := Q v / (Transfer.Sector.Root.Scene.ratio G.s (q v) (Q v))^(G.K+1)
def factor (G : Grid) (v : Site) := Complex.exp (-G.s*L v)*scalar G v
def term (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (out : Bool) (j : ℕ) (z : ℂ) :=
  let v := x.2.2
  (home v out/Q v)^j * F.scene.read out j e κ (input x) (q v) (Q v) (home v out) z
def profile (F : Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (out : Bool) (k : ℕ) (z : ℂ) :=
  ∑ j∈Finset.range (k+1),factor U.G x.2.2^j * term F e κ x out j z
def reserve (F : Source U p f) (j : ℕ) :=
  2^j*(2*((F.scene.rows true j).B+(F.scene.rows false j).B))

lemma reserve_pos (F : Source U p f) (j : ℕ) : 0 < reserve F j := by
  have := (F.scene.rows true j).pos; have := (F.scene.rows false j).pos; unfold reserve; positivity

lemma pref_eq (G : Grid) (v : Site) (w : ℂ) (j : ℕ) (h : Q v ≠ 0) :
    scalar G v^j * (w/Q v)^j= Scene.pref G j (q v) (Q v) w := by
  unfold scalar Scene.pref; rw [div_pow,← pow_mul,div_pow,add_mul,one_mul]
  field_simp [Transfer.Sector.Root.Scene.ratio_ne]

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T
variable (out : Bool) (j : ℕ)

lemma args (hz : ‖z‖ < 2) :
    Scene.args out U.G.s (input x) (q x.2.2) (Q x.2.2) (home x.2.2 out) z ∈ box F.J U.G := by
  obtain ⟨ha,hb,hc⟩ := T.track.ratios U.G.pos.le U.G.small
  refine ⟨?_,?_,?_⟩
  · cases out
    · exact ⟨T.param,ha,by norm_num [Scene.args,Transfer.Sector.Root.Scene.args],
        by norm_num [Scene.args,Transfer.Sector.Root.Scene.args],hz⟩
    exact ⟨T.param,ha,hb,hc,hz⟩
  · rw [mem_ball_zero_iff]
    change ‖(home x.2.2 out)⁻¹‖ < 2
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ (T.point_home out (z:=0) (by simp)).toRange.wlarge).trans_lt (by norm_num)
  rw [mem_ball_zero_iff]
  exact (T.track.residue_weight U.G.pos U.G.small out).trans_lt (by unfold Transfer.Sector.Annulus.space; linarith)

lemma term_hol (hz : ‖z‖ < 2) : AnalyticAt ℂ (term F e κ x out j) z :=
  analyticAt_const.mul (F.scene.read_hol out j κ (T.point_home out (z:=0) (by simp)).side (T.args out hz))

lemma term_le (hz : ‖z‖ < 2) : ‖term F e κ x out j z‖ ≤ reserve F j := by
  have ht := (F.scene.rows out j).read_bound (T.track.envelope U.G.pos U.G.small out T.last)
    (T.point_home out (z:=0) (by simp)).side (T.args out hz)
  have hu : ‖home x.2.2 out/Q x.2.2‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ T.track.total_pos]
    cases out
    · change ‖q x.2.2‖ ≤ _; linarith [T.track.span,T.track.reaches,T.track.total_pos]
    change ‖loc _ _ _‖ ≤ _; linarith [T.track.end_node.bounds.2,T.track.total_pos]
  unfold term reserve; dsimp only; rw [norm_mul,norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) (ht.trans ?_) (norm_nonneg _) (by positivity)
  cases out <;> linarith [(F.scene.rows true j).pos,(F.scene.rows false j).pos]

lemma profile_eq (hz : ‖z‖ ≤ 1) : profile F e κ x out j z =
    (locus F e x).V out j κ (home x.2.2 out) z := by
  let A := locus F e x
  let v := x.2.2
  have ht := F.scene.assemble (σ:=e) (κ:=κ) out j (T.point_home out hz).side
    (fun he => by simp [home,he]) (atEnd F T.track out) (T.args out (hz.trans_lt (by norm_num)))
  refine Eq.trans ?_ ht.symm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : A.energy = Complex.exp (-U.G.s*L v) := by
    change Complex.exp (-U.G.s*(Q v-q v))=_
    rw [Q,add_sub_cancel_left]
  unfold factor term Scene.pick
  change (Complex.exp (-U.G.s*L v)*scalar U.G v)^i * ((home v out/Q v)^i * _) =
    A.energy^i * (Scene.pref U.G i (q v) (Q v) (home v out) * _)
  rw [he,mul_pow,mul_assoc,← mul_assoc (scalar U.G v^i),pref_eq _ _ _ _ (norm_pos_iff.mp T.track.total_pos)]

lemma initial (hz : ‖z‖ ≤ 1) : ‖term F e κ x out 0 z-z‖ ≤ 1/100 := by
  have he := ((T.point_home out hz).deviation out).trans U.mesh.law.share_size
  rw [← T.profile_eq out 0 hz] at he
  simpa [profile] using he

end Regular
end Hilbert16.Interior.Contour.Added
