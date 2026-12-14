module

public import Hilbert16.Transfer.Layer.Weight

@[expose] public section

/-! Independent slow, product and resonant-drift variables for the
endpoint. The two small arguments are exp(-q) and q exp(-q). -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

abbrev Param (Y : Type) := (Y × ℂ) × ℂ
def ext (J : Set Y) := J ×ˢ closedBall (0:ℂ) 1

structure Data (J : Set Y) where
  L : Law (Param Y)
  C : ℝ
  cost_le : L.cost ≤ C
  step : L.step = Prod.snd
  vel : L.vel = fun p => p.1.2
  good : ∀ p ∈ ext J, ∀ w, C*‖w‖ ≤ 1 → ∀ᶠ x in 𝓝 (p,w), L.Valid x

namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {p : Y × ℂ} {q : ℂ}

lemma pos : 0 < D.C := D.L.cost_pos.trans_le D.cost_le

def read (j : ℕ) (u : Slow.Phase (Y × ℂ)) := D.L.profile j (((u.1.1,u.2),1),u.1.2,1)

lemma scale (j : ℕ) : D.L.scale j (p,w) ≤ D.C*((j:ℝ)+1)*‖w‖ := by
  rw [Law.scale,D.step]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.cost_le (by positivity)) (norm_nonneg _)

lemma valid {j : ℕ} (hy : p ∈ ext J) (h : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) : ∀ᶠ x in 𝓝 (p,w), D.L.Valid x := by
  refine D.good _ hy _ (le_trans ?_ h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (norm_nonneg _)

lemma profile (j : ℕ) (hy : p ∈ ext J) (hz : ‖z‖ ≤ 1) (hw : D.C*((j:ℝ)+1)*‖w‖ ≤ 1) :
    AnalyticAt ℂ (D.read j) ((p,z),w) ∧ ‖D.read j ((p,z),w)‖ ≤ D.L.radius := by
  have hp := Law.order (D.valid hy hw) ((D.scale j).trans hw)
  have hs := hp.bound (Slow.tube_one (half_pos D.L.wpos))
  have ht : Good z 1 := .unit hz (by norm_num)
  exact ⟨(hs.hol ht).comp_of_eq
    ((((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod analyticAt_const).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_const)) rfl,hs.bound ht⟩

def family : Slow.Family (ext J) where
  read := D.read
  C := D.C
  M := D.L.radius
  pos := D.pos
  nonneg := D.L.rpos.le
  hol := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).1
  bound := fun j _ hy _ _ hz hw => (D.profile j hy hz hw).2
  decay j p hy z hz := by
    have hc := D.L.cost_pos
    have hs := D.L.rpos
    refine ⟨(D.L.cost*((j:ℝ)+1))^(j+1)*D.L.radius,by positivity,?_⟩
    have hi : Continuous (fun w : ℂ => D.C*((j:ℝ)+1)*‖w‖) := by fun_prop
    filter_upwards [hi.continuousAt.eventually_lt continuousAt_const
      (show D.C*((j:ℝ)+1)*‖(0:ℂ)‖ < 1 by simp)] with w hw
    have ho := Law.order (D.valid hy hw.le) ((D.scale j).trans hw.le)
    have ht := (ho.next (Slow.tube_one (half_pos D.L.wpos))).bound (Good.unit (b := 1) hz (by norm_num))
    rw [Law.scale,D.step,mul_pow] at ht
    exact ht.trans_eq (by ring)

def arg (u : ℂ × Y) : Param Y := ((u.2,u.1*Complex.exp (-u.1)),u.1⁻¹)
def velocity (x : State (ℂ × Y)) := x.1.1 * D.L.field (path (arg x.1) x.1.1 x.2.1,x.2.2)
def input (u : ℂ × Y) := D.L.input (arg u)
def arc := ODE.select D.velocity D.input D.L.radius
def endpt (u : ℂ × Y) := D.arc u right

lemma arg_hol (hq : q ≠ 0) : AnalyticAt ℂ arg (q,y) :=
  (analyticAt_snd.prod (analyticAt_fst.mul analyticAt_fst.neg.cexp)).prod (analyticAt_fst.inv hq)

lemma velocity_hol (hq : q ≠ 0) {s z : ℂ} (h : AnalyticAt ℂ D.L.field (path (arg (q,y)) q s,z)) :
    AnalyticAt ℂ D.velocity ((q,y),s,z) := by
  let x : State (ℂ × Y) := ((q,y),s,z)
  have hu : AnalyticAt ℂ (fun v : State (ℂ × Y) => v.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun v : State (ℂ × Y) => v.2.1) x := analyticAt_fst.comp analyticAt_snd
  have he : AnalyticAt ℂ (fun v : State (ℂ × Y) => path (arg v.1) v.1.1 v.2.1) x := by
    simp only [path_eq]
    exact (((arg_hol (y := y) hq).comp_of_eq analyticAt_fst rfl).prod ht).prod
      ((hu.neg.mul ht).cexp.prod (hu.neg.mul (analyticAt_const.sub ht)).cexp)
  exact hu.mul (h.comp_of_eq (he.prod (analyticAt_snd.comp analyticAt_snd)) rfl)

lemma undamped (h : D.L.Valid (arg (q,y))) {n r : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    (hl : ‖q‖ ≤ n) (he : r ≤ q.re) :
    Undamped D.velocity D.input D.L.radius (weight n r hn hr) (q,y) := by
  have hq := hr.trans_le he
  have hne : q ≠ 0 := fun hz => by simp [hz] at hq
  refine ⟨h.initial.comp (arg_hol hne),fun t z hz => D.velocity_hol hne
    (h.hol (Slow.tube_time D.L.wpos t) (path_good hq.le t) hz),?_⟩
  intro t z w hz hw
  have hi := h.lip_layers (Slow.tube_time D.L.wpos t) (path_good (p := arg (q,y)) hq.le t) hz hw
  let u := path (arg (q,y)) q t
  have ha : ‖u.2.1‖+‖u.2.2‖ ≤ Real.exp (-r*t) + Real.exp (-r*(1-t)) := by
    simp only [u,path_eq,show (1:ℂ)-(t:ℝ) = ↑(1-(t:ℝ)) by push_cast; rfl,layer_norm]
    gcongr
    · exact t.2.1
    · exact sub_nonneg.mpr t.2.2
  rw [velocity,velocity,← mul_sub,norm_mul]
  exact (mul_le_mul hl hi (norm_nonneg _) hn).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hn).trans_eq (mul_assoc _ _ _).symm)

end Data
end Hilbert16.Transfer.Layer

