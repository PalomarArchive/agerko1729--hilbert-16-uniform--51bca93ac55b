module

public import Hilbert16.Interior.LinkTwinKey
public import Hilbert16.Interior.LinkWideBox

@[expose] public section

/-! # A larger annular domain across the zero-slope boundary -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {m n : ℕ} {D : Cone m n} (U : Units D)

def wide : Profile n := ⟨D.fast.left,fun _ => 2*U.A,fun _ => mul_pos zero_lt_two U.positive⟩
def size (D : Cone m n) := Real.exp ‖D.slow.β‖

theorem slow_bound (hp : Bridge.pure D) {a : Amplitudes m} {v : Plane} (hv : -1 ≤ v.2)
    {t : ℝ} (ht : t ∈ Time) : ‖D.slow.val a v t‖ ≤ ‖a‖*size D := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Rates.val,abs_mul,abs_of_pos (layer_positive ..)]
  refine mul_le_mul (norm_le_pi_norm a i) (Real.exp_le_exp.mpr ?_) (layer_positive ..).le (norm_nonneg _)
  have ha : side (D.slow.left i) t ∈ Time := by
    cases D.slow.left i <;> simp [side,Time,ht.1,ht.2]
  have hb : -D.slow.speed v i ≤ D.slow.β i := by
    rw [Rates.speed,(hp i).1,zero_mul,zero_add]
    linarith [mul_le_mul_of_nonneg_left hv (hp i).2.le]
  rw [one_mul]
  exact ((mul_le_mul_of_nonneg_right hb ha.1).trans
    (mul_le_of_le_one_right (hp i).2.le ha.2)).trans ((le_abs_self _).trans (norm_le_pi_norm D.slow.β i))

theorem fast_bound {α : Type} {l : Filter α} {y : α → Plane} {s : ℝ}
    (hL : ∀ᶠ i in l, 0 < (y i).1)
    (hd : Tendsto (fun i => U.s*(y i).2/(y i).1) l (𝓝 s)) (he : Enough U s) :
    ∀ᶠ i in l, ∀ j, 2*U.A*(y i).1 ≤ D.fast.speed (y i) j := by
  refine eventually_all.mpr fun j => ?_
  have hc : Continuous (Dual.rate ((profile U).ω (.inr j))) := continuous_const.add (continuous_const.mul continuous_id)
  have hj : 2*U.A < Dual.rate ((profile U).ω (.inr j)) s := by linarith [he j,U.floor j,U.positive]
  filter_upwards [hL,(hc.continuousAt.tendsto.comp hd).eventually_const_lt hj] with i hi hj
  exact (mul_le_mul_of_nonneg_right hj.le hi.le).trans_eq (speed U D.fast _ hi.ne' j)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {p : Q} {f : Arg Q m n → ℝ} {r : ℝ}

abbrev Room (f : Arg Q m n → ℝ) (p : Q) (r : ℝ) := Envelope f (TwoClock.working (closedBall p r) r) r r (wide U)

structure Good (D : Cone m n) (f : Arg Q m n → ℝ) (e : ℝ) (x : Point Q m n) : Prop where
  valid : x ∈ Interior.valid (D.kernel.field f)
  state : ∀ t ∈ Time, |solution (D.kernel.field f) x t| ≤ e
  slow : ∀ t ∈ Time, ‖D.slow.val x.1.1.2 x.1.2.2 t‖ ≤ e
  fast : ∀ i, 0 ≤ D.fast.speed x.1.2.2 i

theorem solve (G : Room U f p r) (w : Input Q m n) (z : ℝ) (hz : |z| ≤ G.cap)
    (hp : dist w.1.1 p ≤ r) (ha : ‖w.1.2‖*size D ≤ r) (hb : ‖w.2.1‖ ≤ G.cap)
    (hL : 0 ≤ w.2.2.1) (hW : -1 ≤ w.2.2.2)
    (hF : ∀ i, 2*U.A*w.2.2.1 ≤ D.fast.speed w.2.2 i) : Good D f r (w,z) := by
  have hs (t : ℝ) (ht : t ∈ Time) : ‖D.slow.val w.1.2 w.2.2 t‖ ≤ r := (slow_bound U.pure hW ht).trans ha
  have hc (u : Plane) (hu : u ∈ Strip r) : Residual.At G D.kernel w w.2.2.1 u := by
    have h₀ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.1) (w,u) := analyticAt_fst.comp analyticAt_fst
    have h₁ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.2) (w,u) := analyticAt_snd.comp analyticAt_fst
    have hv := analyticAt_snd.comp h₁
    have ht : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.2.1) (w,u) := analyticAt_fst.comp analyticAt_snd
    exact ⟨(analyticAt_fst.comp h₀).prod (D.slow.analytic_val (analyticAt_snd.comp h₀) hv ht),
      D.fast.analytic_val (analyticAt_fst.comp h₁) hv ht,analyticAt_fst.comp hv,analyticAt_const,
      ⟨mem_closedBall.mpr hp,mem_closedBall_zero_iff.mpr (hs _ hu.1)⟩,
      G.controls (fun i => D.fast.fast_bound hu.1 hb i (hF i)),le_of_eq (abs_of_nonneg hL),le_rfl⟩
  obtain ⟨he,hc,_⟩ := Residual.solve hL hz hc
  exact ⟨he,fun t ht => (hc t ht).le,hs,fun i => (mul_nonneg (mul_nonneg zero_le_two U.positive.le) hL).trans (hF i)⟩

end Hilbert16.Interior.Links.Twin
