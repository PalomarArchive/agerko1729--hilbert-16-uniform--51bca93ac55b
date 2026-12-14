module

public import Hilbert16.Interior.LinkStableRead

@[expose] public section

/-! # Removing bounded damping on subintervals by the integrating factor -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q}

abbrev parameter := (coordinates Q).prod Transfer.RealForm.scalar

def residual (w : Phase (Q × ℝ) n) :=
  let b := w.1.1.2*w.1.2
  Real.exp b * B.f (w.1.1.1,w.2.1,Real.exp (-b)*w.2.2)

abbrev Wing (p : Q) := Passage (parameter (Q := Q)) B.layers (residual B) (p,0)

theorem wing (h : AnalyticAt ℝ B.f (p,0,0)) (hr : Bridge.listed B.layers) : Nonempty (Wing B p) := by
  refine passage parameter hr (fun t _ => ?_)
  let x : Phase (Q × ℝ) n := (((p,0),t),0,0)
  have hp : AnalyticAt ℝ (fun w : Phase (Q × ℝ) n => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hb := (analyticAt_snd.comp hp).mul (analyticAt_snd.comp analyticAt_fst)
  refine hb.rexp'.mul (h.comp_of_eq ((analyticAt_fst.comp hp).prod ((analyticAt_fst.comp analyticAt_snd).prod
    (hb.neg.rexp'.mul (analyticAt_snd.comp analyticAt_snd)))) ?_)
  simp [x]

def data (u d : ℝ) (x : Point Q n) : Param (Q × ℝ) n :=
  ((x.1.1,d*W x),B.layers.cut x.1.2.1 (L x) u d,state B u x)

def damped (u d : ℝ) (x : Point Q n) (t : ℝ) :=
  Real.exp (d*W x*t)*solution B.F x (u+d*t)

theorem factor_motion (hb : B.weighted = false) {x : Point Q n} (hv : x ∈ valid B.F)
    (u d t : ℝ) (ht : u+d*t ∈ Time) :
    HasDerivAt (damped B u d x)
      (pure B.layers (residual B) (d*L x) (data B u d x) t (damped B u d x t)) t := by
  have h := motion B (x := x) hb u d t ((solves hv).2 _ ht).1
  refine ((((hasDerivAt_id' t).const_mul (d*W x)).exp).mul h).congr_deriv ?_
  have he (a b : ℝ) : Real.exp (-a)*(Real.exp a*b) = b := by
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  simp only [pure,residual,data,damped,force,cut,he]
  rw [show x.1.2.2.2 = W x from rfl,show x.1.2.2.1 = L x from rfl]
  ring

def roomSize (H : Wing B p) := H.ε / Real.exp H.ε

theorem roomSize_pos (H : Wing B p) : 0 < roomSize B H := div_pos H.pos (Real.exp_pos _)
theorem roomSize_le (H : Wing B p) : roomSize B H ≤ H.ε := div_le_self H.pos.le (Real.one_le_exp H.pos.le)

theorem wing_stage (H : Wing B p) (hb : B.weighted = false) {x : Point Q n}
    (h : Good B (roomSize B H) x) {d u : ℝ} (hd : 0 < d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time)
    (hW : |d*W x| ≤ H.ε) (hL : H.threshold < d*L x) (hp : dist x.1.1 p ≤ H.ε) (ha : ‖x.1.2.1‖ ≤ H.ε) :
    dist (data B u d x) ((p,0),0,0) ≤ H.ε ∧
    H.endpoint (d*L x) (data B u d x) = ↑(Real.exp (d*W x)*state B (u+d) x) := by
  have hp' : dist (data B u d x) ((p,0),0,0) ≤ H.ε := small_param.mpr
    ⟨by simpa [data,Prod.dist_eq] using And.intro hp hW,
      (B.layers.norm_cut _ (pos_of_mul_pos_right (H.positive.trans hL) hd.le).le h₀ h₁).trans ha,
      (h.2 _ h₀).trans (roomSize_le B H)⟩
  refine ⟨hp',?_⟩
  have hi : damped B u d x 0 = (data B u d x).2.2 := by simp [damped,data,state]
  have he (t) (ht : t ∈ Time) : |damped B u d x t| ≤ H.ε := by
    have hk := (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hW) ht.1).trans
      (mul_le_of_le_one_right H.pos.le ht.2)
    have hr := (le_div_iff₀ (Real.exp_pos H.ε)).mp (h.2 _ (inside h₀ h₁ hd.le ht))
    rw [damped,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (abs_nonneg _)).trans hr
  have hv := H.read hL hp' hi (fun t ht => ⟨he _ ht,factor_motion B hb h.1 u d t (inside h₀ h₁ hd.le ht)⟩)
  simpa only [damped,mul_one,state] using hv

end Hilbert16.Interior.Links.Relax

