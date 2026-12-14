module

public import Hilbert16.Transfer.ODE.Resonance
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Two independent complex coordinates for slow time and the fast phase. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def tube (a : ℝ) : Set ℂ := ⋃ t : Time, ball (clock t) a

lemma tube_open (a) : IsOpen (tube a) := isOpen_iUnion fun _ => isOpen_ball

variable {a b d : ℝ} {s z : ℂ}

lemma tube_time (ha : 0 < a) (t : Time) : clock t ∈ tube a :=
  mem_iUnion_of_mem t (mem_ball_self ha)

lemma tube_zero (ha : 0 < a) : (0:ℂ) ∈ tube a := tube_time ha left
lemma tube_one (ha : 0 < a) : (1:ℂ) ∈ tube a := tube_time ha right

lemma norm_time (t : Time) : ‖clock t‖ ≤ 1 := by
  change ‖(↑(t:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact t.2.2

lemma tube_bound (ha : a ≤ 1) (hs : s ∈ tube a) : ‖s‖ ≤ 2 := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp hs
  have h : ‖s-clock t‖ < a := by simpa [dist_eq_norm] using ht
  linarith [norm_sub_norm_le s (clock t),norm_time t]

lemma tube_mul_time (hs : s ∈ tube a) (t : Time) : s*clock t ∈ tube a := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hs
  let v : Time := ⟨(u:ℝ)*t,mul_nonneg u.2.1 t.2.1,(mul_le_of_le_one_right u.2.1 t.2.2).trans u.2.2⟩
  refine mem_iUnion_of_mem v ?_
  rw [mem_ball,dist_eq_norm,show clock v = clock u * clock t from Complex.ofReal_mul _ _,← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_time t)).trans_lt (by simpa [dist_eq_norm] using hu)

lemma tube_loss (hab : b+d ≤ a) (hs : s ∈ tube b) : closedBall s d ⊆ tube a := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp hs
  intro w hw
  refine mem_iUnion_of_mem t ?_
  change dist w (clock t) < a
  change dist w s ≤ d at hw
  change dist s (clock t) < b at ht
  linarith [dist_triangle w s (clock t)]

lemma tube_mono (hab : b ≤ a) : tube b ⊆ tube a :=
  iUnion_mono fun _ => ball_subset_ball hab

abbrev Phase (P : Type*) := (P × ℂ) × ℂ

def speed (f : Phase P → ℂ) (w : Phase P) := fderiv ℂ f w ((0,1),0)

variable {p : P} {f : Phase P → ℂ} {w : Phase P}

lemma speed_hol (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (speed f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ (((0,1),0):Phase P)).analyticAt _).comp h.fderiv

lemma speed_deriv (h : AnalyticAt ℂ f ((p,s),z)) :
    HasDerivAt (fun t => f ((p,t),z)) (speed f ((p,s),z)) s :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_const s p).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s z))

lemma mixed (h : AnalyticAt ℂ f w) : slope (speed f) w = speed (slope f) w := by
  have h' (u v : Phase P) :
      fderiv ℂ (fun w => fderiv ℂ f w u) w v = fderiv ℂ (fderiv ℂ f) w v u := by
    have hh := (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp w h.fderiv.differentiableAt.hasFDerivAt
    exact congrArg (fun l : Phase P →L[ℂ] ℂ => l v) hh.fderiv
  exact (h' _ _).trans ((h.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _).trans (h' _ _).symm)

lemma cauchy {g : ℂ → ℂ} {R : ℝ} {u : ℂ}
    (hd : 0 < d) (hg : ∀ x ∈ closedBall u d, DifferentiableAt ℂ g x ∧ ‖g x‖ ≤ R) :
    ‖deriv g u‖ ≤ R/d := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    ⟨fun x hx => (hg x (ball_subset_closedBall hx)).1.differentiableWithinAt,
     fun x hx => (hg x (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    (fun x hx => (hg x (sphere_subset_closedBall hx)).2)

end Hilbert16.Transfer.Slow

