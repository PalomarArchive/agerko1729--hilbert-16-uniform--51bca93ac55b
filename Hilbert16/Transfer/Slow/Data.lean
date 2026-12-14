module

public import Hilbert16.Transfer.Slow.Truncate

@[expose] public section

/-! Parameters, small input, and a bounded holomorphic field for the
stable model. Dependence on the reciprocal rate is allowed. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

structure Data (J : Set Y) where
  openJ : IsOpen J
  L : Law (Y × ℂ)
  C : ℝ
  cost_le : L.cost ≤ C
  step : L.step = Prod.snd
  good : ∀ y ∈ J, ∀ w, C*‖w‖ ≤ 1 → L.Valid (y,w)

namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}

lemma pos : 0 < D.C := D.L.cost_pos.trans_le D.cost_le
lemma rpos : 0 < D.L.radius := D.L.spos.trans_le D.L.small_le

def read (j : ℕ) (p : Phase Y) := D.L.profile j (((p.1.1,p.2),1),p.1.2)

lemma scale (j : ℕ) : D.L.scale j (y,w) ≤ D.C*((j:ℝ)+1)*‖w‖ := by
  rw [Law.scale,D.step]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.cost_le (by positivity)) (norm_nonneg _)

lemma valid {j : ℕ} (hy : y ∈ J) (h : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) : D.L.Valid (y,w) := by
  refine D.good _ hy _ (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (norm_nonneg _)

lemma profile (j : ℕ) (hy : y ∈ J) (hz : ‖z‖ ≤ 1) (hw : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) :
    AnalyticAt ℂ (D.read j) ((y,z),w) ∧ ‖D.read j ((y,z),w)‖ ≤ D.L.radius := by
  have hp := Law.profile_bound (D.valid hy hw) j ((D.scale j).trans hw)
  have hs := tube_one (half_pos D.L.wpos)
  have ht : ‖z‖ < 2 := by linarith
  exact ⟨(hp.hol hs ht).comp_of_eq
    ((((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod analyticAt_const).prod
      (analyticAt_snd.comp analyticAt_fst)) rfl,hp.bound hs ht⟩

def family : Family J where
  read := D.read
  C := D.C
  M := D.L.radius
  pos := D.pos
  nonneg := D.rpos.le
  hol := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).1
  bound := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).2
  decay j y hy z hz := by
    have hc := D.L.cost_pos
    have hg := D.L.gain_pos
    have hs := D.L.spos
    refine ⟨D.L.gain*(D.L.cost*((j:ℝ)+1))^(j+1)*D.L.small,by positivity,?_⟩
    have hi : Continuous (fun w : ℂ => D.C*((j:ℝ)+1)*‖w‖) := by fun_prop
    filter_upwards [hi.continuousAt.eventually_lt continuousAt_const
      (show D.C*((j:ℝ)+1)*‖(0:ℂ)‖ < 1 by simp)] with w hw
    have he := Law.profile_diff (D.valid hy hw.le) j ((D.scale j).trans hw.le)
    have ht := he.bound (tube_one (half_pos D.L.wpos)) (show ‖z‖ < 2 by linarith)
    rw [Law.scale,D.step,mul_pow] at ht
    exact ht.trans_eq (by ring)

def far := max 1 (max D.C (max (2*D.L.size) (D.L.size/(D.L.radius-D.L.small))))
def domain := {u : ℂ × Y | D.far < u.1.re ∧ u.2 ∈ J}
def arg (u : ℂ × Y) := (u.2,u.1⁻¹)
def velocity (u : State (ℂ × Y)) := D.L.field ((arg u.1,u.2.1),u.2.2)
def input (u : ℂ × Y) := D.L.initial (arg u)

lemma one_le : 1 ≤ D.far := le_max_left _ _
lemma re_pos {u} (hu : u ∈ D.domain) : 0 < u.1.re :=
  zero_lt_one.trans (D.one_le.trans_lt hu.1)
lemma ne_zero {u} (hu : u ∈ D.domain) : u.1 ≠ 0 := fun he => by simpa [he] using D.re_pos hu

lemma arg_hol {u} (hu : u ∈ D.domain) : AnalyticAt ℂ arg u :=
  analyticAt_snd.prod (analyticAt_fst.inv (D.ne_zero hu))

lemma arg_good {u} (hu : u ∈ D.domain) : D.L.Valid (arg u) := by
  refine D.good _ hu.2 _ ?_
  rw [norm_inv,← div_eq_mul_inv,div_le_one (norm_pos_iff.mpr (D.ne_zero hu))]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    (hu.1.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

theorem stable : Stable D.velocity Prod.fst D.input D.domain D.L.radius D.L.size := by
  refine ⟨(isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (D.openJ.preimage continuous_snd), D.rpos,D.L.mpos,
    fun _ h => (D.arg_good h).hinitial.comp (D.arg_hol h),fun _ _ => analyticAt_fst,?_,?_,?_,?_⟩
  · intro u hu
    have he := D.re_pos hu
    have hr : 0 < D.L.radius-D.L.small := by
      have hp := D.L.spos
      linarith [D.L.radius_le,show 0 < 4*D.L.small*Real.exp (2*D.L.size) by positivity]
    have ht := hu.1
    simp only [far,max_lt_iff] at ht
    refine ⟨he,?_,(div_le_iff₀ he).mpr (by linarith [ht.2.2.1])⟩
    have hi := (D.arg_good hu).initial_le
    have hk : D.L.size/u.1.re < D.L.radius-D.L.small :=
      (div_lt_iff₀ he).mpr (by simpa [mul_comm] using (div_lt_iff₀ hr).mp ht.2.2.2)
    unfold input
    linarith
  · intro u hu t z hz
    exact ((D.arg_good hu).hol (tube_time D.L.wpos t) hz).comp_of_eq
      ((((D.arg_hol hu).comp_of_eq analyticAt_fst rfl).prod (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp analyticAt_snd)) rfl
  · exact fun u hu t _ hz => (D.arg_good hu).bound (tube_time D.L.wpos t) hz
  exact fun u hu t _ _ hz hw => (D.arg_good hu).lip (tube_time D.L.wpos t) hz hw

end Data
end Hilbert16.Transfer.Slow

