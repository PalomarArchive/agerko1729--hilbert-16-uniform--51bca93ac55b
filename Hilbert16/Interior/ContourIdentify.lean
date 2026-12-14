module

public import Hilbert16.Interior.ContourJourney
public import Hilbert16.Interior.ContourMarks
public import Hilbert16.Transfer.ODE.Line

@[expose] public section

/-! # Cutting a known solution into a chain on the oriented contour -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Journey
variable {X P A : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup A] [NormedSpace ℂ A]
    {D : Journey X P A} {x : Trial X} {a : ℝ} {w w' : ℝ → ℝ}

def velocity (D : Journey X P A) (i : Leg) (x : X) (t z : ℂ) :=
  -(D.along i).damp x*z + (D.along i).force D.f ((x,0),t,z)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℂ A] in
theorem Safe.identify (h : D.Safe x) (ha : 0 ≤ a) (hu : 2*a ≤ 1) (hz : (↑(w 0):ℂ) = x.2)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,|w t| ≤ D.radius) (hd : ∀ t ∈ Icc (0:ℝ) 1,HasDerivAt w (w' t) t)
    (hf : ∀ i t,t ∈ Icc (0:ℝ) 1 → D.velocity i x.1 t (w (mark a D.up i t)) = ↑(delta a i*w' (mark a D.up i t))) :
    D.finish x = ↑(w 1) := by
  let v (i : Leg) (t : ℝ) : ℂ := w (mark a D.up i t)
  have step i z (he : v i 0 = z) : D.read i (x.1,z) (v i) := by
    refine ⟨he,fun t => ?_,fun t => ?_⟩
    · simp only [v,Complex.norm_real,Real.norm_eq_abs]
      exact hb _ (range_mark ha hu D.up i t.2)
    have hm : HasDerivAt (mark a D.up i) (delta a i) (t:ℝ) :=
      (((hasDerivAt_id' (t:ℝ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hw := (hd _ (range_mark ha hu D.up i t.2)).comp (t:ℝ) hm
    change HasDerivAt (v i) (D.velocity i x.1 (↑(t:ℝ)) (w (mark a D.up i t))) (t:ℝ)
    rw [hf i _ t.2,mul_comm]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (t:ℝ) hw
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := start_marks a D.up
  have hs : D.Chain x (v (initial D.up)) (v .middle) (v (initial (!D.up))) :=
    ⟨step _ _ (by simp only [v,h₀,hz]),step _ _ (by simp only [v,h₁,h₂]),step _ _ (by simp only [v,h₃,h₄])⟩
  rw [h.unique _ _ _ hs]
  simp only [v,h₅]

end Hilbert16.Interior.Contour.Journey
