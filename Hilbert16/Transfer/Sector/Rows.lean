module

public import Hilbert16.Transfer.Sector.Kernel
public import Hilbert16.Transfer.Gevrey.Bounds

@[expose] public section

/-! Sectorial sums grouped by the positive slow charge. The
two choices of continuation have a common inverse-power jet. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


def half (σ : Bool) (b : ℝ) : Plane :=
  ⟨if σ then 1 else -1,by split_ifs <;> norm_num,max 1 b,le_max_left _ _⟩

def growth (s : ℝ) (n : ℕ) (z : ℂ) := Real.exp ((s*n)*Real.log (max 1 (n/‖z‖)))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

structure Row (J : Set Y) (b s : ℝ) where
  fn : Bool → ℕ → ℂ × Y → ℂ
  jet : ℕ → ℕ → Y → ℂ
  B : ℝ
  A : ℝ
  pos : 0 < B
  large : 1 ≤ A
  hol : ∀ σ n, AnalyticOnNhd ℂ (fn σ n) ((half σ b).region ×ˢ J)
  analytic : ∀ n j, AnalyticOnNhd ℂ (jet n j) J
  coeff : ∀ n j y, y ∈ J → ‖jet n j y‖ ≤ Gevrey.major (B*(1/16)^n) A j
  error : ∀ σ n j z, z ∈ (half σ b).region → ∀ y ∈ J,
    ‖fn σ n (z,y) - Gevrey.sum (fun i => jet n i y * z⁻¹^i) j‖ ≤
      Gevrey.major (B*(1/16)^n * growth s n z) (A/‖z‖) j

def Row.read (H : Row J b s) (σ : Bool) (u : ℝ) (z x : ℂ) (y : Y) :=
  Gevrey.truncate u (fun n => x^n * H.fn σ n (z,y))

lemma Row.bound (H : Row J b s) (σ : Bool) (n : ℕ) (hz : z ∈ (half σ b).region) {y : Y} (hy : y ∈ J) :
    ‖H.fn σ n (z,y)‖ ≤ H.B*(1/16)^n * growth s n z := by
  simpa [Gevrey.major,Gevrey.sum_zero] using H.error σ n 0 z hz y hy

end Hilbert16.Transfer.Sector

