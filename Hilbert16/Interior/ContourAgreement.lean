module

public import Hilbert16.Interior.ContourTransfer
public import Hilbert16.Interior.ContourIdentify
public import Hilbert16.Interior.ContourRecovered
public import Hilbert16.Interior.LinkLayers

@[expose] public section

/-! # Complexification of the residual analytic germ -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

variable {Y P : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    (D : Transfer.RealForm Y P) {n : ℕ}

def cast (x : Links.Action.Point Y n) : Trial (Input P n) :=
  ((D.toC x.1.1,(amps n).toC x.1.2.1,realSite x.1.2.2),x.2)

def Agrees (f : KernelArg Y n → ℝ) (g : Phase P (Amps n) → ℂ) (p : Y) (r : ℝ) :=
  ∀ y a z,dist y p ≤ r → ‖a‖ ≤ r → |z| ≤ r →
    residue g (D.toC y) ((amps n).toC a) z = ↑(f (y,a,z)-f (y,0,z))

theorem agrees {f : KernelArg Y n → ℝ} {p : Y} (h : AnalyticAt ℝ f (p,0,0)) :
    AnalyticAt ℂ ((Links.param D n).extension f) (D.toC p,0,0) ∧
    ∃ r > (0:ℝ),Agrees D f ((Links.param D n).extension f) p r := by
  let A := Links.param D n
  have hz : A.toC (p,0,0) = (D.toC p,0,0) := by
    change (D.toC p,(amps n).toC 0,Transfer.RealForm.scalar.toC 0) = _
    simp
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  refine ⟨hz ▸ (A.extended h).1,r/2,half_pos hr,fun y a z hy ha hv => ?_⟩
  have hf b (he : ‖b‖ ≤ r/2) : A.extension f (D.toC y,(amps n).toC b,↑z) = ↑(f (y,b,z)) := by
    have hp : dist (y,b,z) (p,0,0) ≤ r/2 := by
      simp only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_le_iff]
      exact ⟨hy,he,hv⟩
    exact (A.extended (hb (hp.trans_lt (half_lt_self hr)))).2
  have he := hf 0 (by simpa using (half_pos hr).le)
  rw [map_zero] at he
  change residue (A.extension f) _ _ _ = _
  rw [residue,hf a ha,he,Complex.ofReal_sub]

end Hilbert16.Interior.Contour

