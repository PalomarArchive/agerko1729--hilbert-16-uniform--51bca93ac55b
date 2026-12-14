module

public import Hilbert16.Insertion.CoreOps
public import Hilbert16.Insertion.RootSlope
public import Hilbert16.Implicit.Graph

@[expose] public section

/-! Bounded mixed derivatives for regular implicit equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags Implicit

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set P} {K : P × E → E} {A : E →L[ℝ] E} {x : E} {r : ℝ} {l : Filter P}

theorem root_inverse (H : RootBox U K A x r) {z : P} (hz : z ∈ U) :
    ‖Ring.inverse (ds K (z,H.root z))‖ ≤ 2*‖A‖ := by
  let J := ds K (z,H.root z)
  have hu := H.sheet.regular z hz
  have hv := Metric.ball_subset_closedBall (H.spec hz).1
  have hk := ds_eq (H.analytic z hz _ hv).differentiableAt
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hd := (H.localNewton z hz).linear_bound hv (Ring.inverse J v)
  rw [← hk] at hd
  have he : J (Ring.inverse J v) = v := DFunLike.congr_fun (Ring.mul_inverse_cancel J hu) v
  change ‖Ring.inverse J v‖ ≤ 2*‖A (J (Ring.inverse J v))‖ at hd
  rw [he] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)).trans_eq (mul_assoc _ _ _).symm)

theorem root_along (H : RootBox U K A x r) {v : P → ℝ} (hu : U ∈ l) (hv : Tendsto v l atTop) :
    RegularAlong l v id K H.root := by
  constructor
  · filter_upwards [hu] with p hp
    filter_upwards [H.openSet.eventually_mem hp] with q hq
    exact ⟨(H.openSet.eventually_mem hq).mono fun _ h => (H.spec h).2,
      (H.analytic_root q hq).differentiableAt,
      (H.analytic q hq _ (Metric.ball_subset_closedBall (H.spec hq).1)).differentiableAt,
      H.sheet.regular q hq⟩
  apply Rate.bounded hv
  filter_upwards [hu] with p hp
  exact root_inverse H hp

private theorem same_jets {ι : Type*} {l : Filter ι} {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ι → X} {v : ι → ℝ} {f g : X → F} {k : ℕ}
    (h : Implicit.Jets l v 0 x x k f g) : Implicit.Jets l v 0 x x k f f := by
  induction k generalizing F with
  | zero => exact Compared.same h.value.left
  | succ k ih => exact ⟨Compared.same h.value.left,h.2.1,h.2.1,ih h.2.2.2⟩

theorem Core.root (H : RootBox U K A x r) (hu : U ∈ l) (ht : Tendsto H.root l (𝓝 x))
    (h : Core (l ×ˢ 𝓝 x) K) : Core l H.root := by
  apply Core.of_rates
  · filter_upwards [hu] with z hz
    exact H.analytic_root z hz
  intro p hp v hv k
  have hb : Rate p v 0 H.root := Rate.bounded hv
    ((ht.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  cases k with
  | zero => exact hb
  | succ k =>
    have hs := root_along H (hp hu) hv
    have hd := (h.diff.rate (k := k) ((tendsto_id.prodMk ht).mono_left hp) hv).jets le_rfl
    have he : Implicit.Jets p v 0 (graph H.root) (graph H.root) k (fderiv ℝ K) (fderiv ℝ K) := by
      exact same_jets hd
    exact JetRate.of_jets (Implicit.Jets.implicit hv hs hs (Compared.same hb) he)

end Hilbert16.Insertion
