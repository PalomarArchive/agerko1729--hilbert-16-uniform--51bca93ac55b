module

public import Hilbert16.Interior.SectorPull
public import Hilbert16.Flags.RootContour

@[expose] public section

/-! # Substitution of a bounded parameter by a Cauchy integral -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}


open Function RootContour Metric
variable {b : ℂ} {R : ℝ} (hr : 0 < R)

def sample (f : ℂ → ℂ) (z : ℂ) := CompactJet.mean (contour b hr.le) (fun t => (t-z)⁻¹*f t)

theorem sample_eq {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticOnNhd ℂ f (closedBall b R)) (hz : z ∈ ball b R) :
    sample (b:=b) hr f z = f z := by
  have hne (w : ℂ) (hw : w ∈ sphere b R) : w-z ≠ 0 := by
    rintro h; rw [sub_eq_zero.mp h] at hw
    exact (mem_ball.mp hz).ne (mem_sphere.mp hw)
  have hc : ContinuousOn (fun t => (t-z)⁻¹*f t) (sphere b R) := ((continuousOn_id.sub continuousOn_const).inv₀ hne |>.mul
    (ha.continuousOn.mono sphere_subset_closedBall))
  rw [sample,mean_eq hr.le hc]
  exact cauchy ha.differentiableOn hz

def sampled (F : Point n (Y × ℂ) → ℂ) (U : Point n Y → ℂ) (w : Point n Y) :=
  sample (b:=b) hr (fun t => F (w.1,w.2,t)) (U w)

variable [CompleteSpace Y] {P} {F : Point n (Y × ℂ) → ℂ} {f' : Y × ℂ → ℂ}

theorem Normal.sample (hu : P.Normal W hq g)
    (hf : (P.over (sphere b R)).Normal F hq f') (hb : ∀ y ∈ J,g y ∈ ball b R) :
    P.Normal (sampled (b:=b) hr F W) hq (fun y => Canvas.sample (b:=b) hr (fun t => f' (y,t)) (g y)) := by
  have : Nonempty (sphere b R) := ⟨⟨b+(R:ℂ),by simp [abs_of_pos hr]⟩⟩
  have : CompactSpace (sphere b R) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Q := P.over (sphere b R)
  have hv := Q.ordinary (g:=(Prod.snd : Y × ℂ → ℂ)) (fun _ _ => analyticAt_snd) hq
  have hh := hu.over (sphere b R)
  have he (w : Y × ℂ) (hw : w ∈ J ×ˢ sphere b R) : w.2-g w.1 ≠ 0 := by
    intro h
    have hy := mem_sphere.mp hw.2
    rw [sub_eq_zero.mp h] at hy
    exact (mem_ball.mp (hb _ hw.1)).ne hy
  have hA := Normal.combine hv hh (F:=fun p => (p.1-p.2)⁻¹)
    (fun w hw => (analyticAt_fst.sub analyticAt_snd).inv (he w hw))
  have hB := Normal.combine hA hf (F:=fun p => p.1*p.2) (fun _ _ => analyticAt_fst.mul analyticAt_snd)
  exact hB.average (contour b hr.le)

end Canvas
end Hilbert16.Flags.Layout
