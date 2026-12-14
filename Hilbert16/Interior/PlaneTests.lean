module

public import Hilbert16.Interior.PlaneLocus
public import Hilbert16.Interior.SubanalyticCuts

@[expose] public section

/-! # Analytic tests for the types of projected planar pieces -/

noncomputable section
open Set Function Filter Dulac Module
open scoped Topology
namespace Hilbert16.Geometry.PlaneTests
open TangentDirections

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

abbrev Label := Option (Option Bool)

def row (b : Option Bool) (w : Plane) : Plane →L[ℝ] ℝ :=
  match b with
  | some i => axis i
  | none => w.1 • axis false - w.2 • axis true

theorem row_none (w z : Plane) : row none w z = det w z := rfl

variable (F : P × X → Y) (u w : P × X → Plane) (B : Y →L[ℝ] X)

def test (b : Label) (z : P × X) : ℝ :=
  match b with
  | none => Domain.quad (w z)
  | some i => Domain.quad (fun j => row i (w z) (fderiv ℝ u z (dir F B j z)))

variable {F u w B}

theorem analytic {z : P × X} (hF : AnalyticAt ℝ F z) (hu : AnalyticAt ℝ u z)
    (hw : AnalyticAt ℝ w z) (b : Label) : AnalyticAt ℝ (test F u w B b) z := by
  rcases b with _|b
  · exact (Domain.analytic_quad _).comp hw
  have h (j) : AnalyticAt ℝ (fun a => fderiv ℝ u a (dir F B j a)) z :=
    analytic_bilin (ContinuousLinearMap.id ℝ _) hu.fderiv (analytic_dir hF j)
  have ht (j) : AnalyticAt ℝ (fun a => row b (w a) (fderiv ℝ u a (dir F B j a))) z := by
    rcases b with _|i
    · exact ((analyticAt_fst.comp hw).mul (analyticAt_snd.comp (h j))).sub
        ((analyticAt_snd.comp hw).mul (analyticAt_fst.comp (h j)))
    exact ((axis i).analyticAt _).comp (h j)
  exact (Domain.analytic_quad _).comp (analyticAt_pi_iff.mpr ht)

theorem zero {p : P} {x : X} {b : Option Bool} (hF : AnalyticAt ℝ F (p,x))
    (hu : AnalyticAt ℝ u (p,x)) (hd : minor F B (p,x) ≠ 0) :
    test F u w B (some b) (p,x) = 0 ↔ ∀ v, fderiv ℝ (fun y => F (p,y)) x v = 0 →
      row b (w (p,x)) (fderiv ℝ (fun y => u (p,y)) x v) = 0 := by
  rw [← jac_eq hF,← jac_eq hu]
  let A := jac F (p,x)
  let L := (row b (w (p,x))).comp (jac u (p,x))
  let g := fun j => L (tangent A B (finBasis ℝ X j))
  change Domain.quad g = 0 ↔ ∀ v, A v = 0 → L v = 0
  rw [show Domain.quad g = 0 ↔ g = 0 by simp [Domain.quad]]
  constructor
  · intro he v hv
    rw [expansion hv hd,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,show L _ = 0 from congrFun he i,smul_zero]
  intro he
  funext i
  exact he _ (null ..)

variable {p : P} {s : Set X} {V : Plane → Plane}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem infer_test {A B : X → Prop} (h : UniformTest s A) (he : ∀ x ∈ s, A x ↔ B x) :
    UniformTest s B := by
  rcases h with h|h
  · exact Or.inl fun x hx => (he _ hx).mp (h x hx)
  exact Or.inr fun x hx => (he _ hx).not.mp (h x hx)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem infer_not {A B : X → Prop} (h : UniformTest s A) (he : ∀ x ∈ s, A x ↔ ¬ B x) :
    UniformTest s B := by
  rcases infer_test h he with h|h
  · exact Or.inr h
  exact Or.inl fun x hx => not_not.mp (h x hx)

def slice (u : P × X → Y) (p : P) := fun x => u (p,x)

theorem kind (hs : GlobalGraph.Locus (slice F p) s)
    (hF : ∀ x ∈ s, AnalyticAt ℝ F (p,x)) (hu : ∀ x ∈ s, AnalyticAt ℝ u (p,x))
    (hm : ∀ x ∈ s, minor F B (p,x) ≠ 0)
    (hv : ∀ x ∈ s, ∃ b : ℝ, b ≠ 0 ∧ w (p,x) = b • V (u (p,x)))
    (he : ∀ x ∈ s, LowRank (slice F p) (slice u p) x)
    (ht : ∀ b, UniformTest s (fun x => test F u w B b (p,x) = 0)) :
    Kind V (slice u p '' s) := by
  apply image_kind hs (fun x hx => (hu _ hx).comp (analyticAt_const.prod analyticAt_id)) he
  · intro i
    apply infer_not (ht (some (some i)))
    intro x hx
    rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
    simp only [Active,not_exists,not_and,not_not,row]
    rfl
  · apply infer_test (ht none)
    intro x hx
    obtain ⟨b,hb,hv⟩ := hv x hx
    simp [test,Domain.quad,hv,hb]
  apply infer_not (ht (some none))
  intro x hx
  obtain ⟨b,hb,hv⟩ := hv x hx
  rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
  simp only [Crossing,not_exists,not_and,not_not,row_none,hv,CutGraph.det_scale,mul_eq_zero,hb,false_or]
  rfl

end Hilbert16.Geometry.PlaneTests
