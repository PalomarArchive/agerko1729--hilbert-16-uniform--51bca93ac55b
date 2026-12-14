module

public import Hilbert16.Interior.ContourStep
public import Hilbert16.Interior.Bounds

@[expose] public section

/-! # A holomorphic residual is Lipschitz in state with constant proportional to the active profiles -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {P A : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]

abbrev Phase (P A : Type) := P × A × ℂ
def residue (f : Phase P A → ℂ) (p : P) (a : A) (z : ℂ) := f (p,a,z)-f (p,0,z)
def sense (f : Phase P A → ℂ) (x : Phase P A) := fderiv ℂ f x (0,0,1)

structure Kernel (f : Phase P A → ℂ) (y : P) where
  r : ℝ
  M : ℝ
  pos : 0 < r
  bound : 0 < M
  hol : AnalyticOnNhd ℂ f (closedBall (y,0,0) r)
  size : ∀ p a z, dist p y ≤ r → ‖a‖ ≤ r → ‖z‖ ≤ r → ‖residue f p a z‖ ≤ M*‖a‖
  lip : ∀ p a z w, dist p y ≤ r → ‖a‖ ≤ r → ‖z‖ ≤ r → ‖w‖ ≤ r →
    ‖residue f p a z - residue f p a w‖ ≤ M*‖a‖*‖z-w‖

variable {f : Phase P A → ℂ} {y p : P} {a : A} {z : ℂ}

omit [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] in
theorem sense_deriv (h : AnalyticAt ℂ f (p,a,z)) : HasDerivAt (fun t => f (p,a,t)) (sense f (p,a,z)) z :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const z p).prodMk
    ((hasDerivAt_const z a).prodMk (hasDerivAt_id' z)))

omit [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]
  [NormedSpace ℂ P] [NormedSpace ℂ A] in
theorem in_phase {r : ℝ} (hp : dist p y ≤ r) (ha : ‖a‖ ≤ r) (hz : ‖z‖ ≤ r) :
    (p,a,z) ∈ closedBall (y,0,0) r := by
  simpa [Prod.dist_eq] using And.intro hp (And.intro ha hz)

theorem kernel (hf : AnalyticAt ℂ f (y,0,0)) : Nonempty (Kernel f y) := by
  have hs : AnalyticAt ℂ (sense f) (y,0,0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,0,1):Phase P A)).analyticAt _).comp hf.fderiv
  have ht : AnalyticAt ℝ (fun x => (f x,sense f x)) (y,0,0) := (hf.prod hs).restrictScalars
  obtain ⟨K,U,hU,hK⟩ := (ht.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually_analyticAt.and hU)
  let M := (K:ℝ)+1
  have hm : 0 < M := by unfold M; positivity
  have he p a z (hp : dist p y ≤ r) (ha : ‖a‖ ≤ r) (hz : ‖z‖ ≤ r) :
      HasDerivAt (residue f p a) (residue (sense f) p a z) z ∧
      ‖residue f p a z‖ ≤ M*‖a‖ ∧ ‖residue (sense f) p a z‖ ≤ M*‖a‖ := by
    obtain ⟨hv,h₁⟩ := hb (in_phase hp ha hz)
    obtain ⟨hw,h₂⟩ := hb (in_phase hp (by simpa using hr.le : ‖(0:A)‖ ≤ r) hz)
    have hd := hK.dist_le_mul _ h₁ _ h₂
    have hn : dist (p,a,z) (p,(0:A),z) = ‖a‖ := by simp [Prod.dist_eq]
    rw [hn,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at hd
    exact ⟨(sense_deriv hv).sub (sense_deriv hw),max_le_iff.mp
      (hd.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)))⟩
  refine ⟨⟨r,M,hr,hm,fun _ h => (hb h).1,fun _ _ _ hp ha hz => (he _ _ _ hp ha hz).2.1,?_⟩⟩
  intro p a z w hp ha hz hw
  have h t (ht : t ∈ closedBall 0 r) := he p a t hp ha (mem_closedBall_zero_iff.mp ht)
  refine (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (h t ht).1.differentiableAt) (fun t ht => ?_) (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  rw [(h t ht).1.deriv]
  exact (h t ht).2.2

end Hilbert16.Interior.Contour

