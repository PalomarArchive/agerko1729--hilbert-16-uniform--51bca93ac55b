module

public import Hilbert16.Interior.ContourStage
public import Hilbert16.Interior.ContourLayer

@[expose] public section

/-! # Composition of the three analytic segment maps -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

structure Journey (X P A : Type) where
  up : Bool
  along : Leg → Stage X P A
  f : Phase P A → ℂ
  radius : ℝ

namespace Journey
variable {X P A : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup A] [NormedSpace ℂ A]
    (D : Journey X P A)

def applyAt (i : Leg) := (D.along i).value D.f D.radius
def start (x : Trial X) := D.applyAt (initial D.up) x
def middle (x : Trial X) := D.applyAt .middle (x.1,D.start x)
def finish (x : Trial X) := D.applyAt (initial (!D.up)) (x.1,D.middle x)
def read (i : Leg) (x : Trial X) (v : ℝ → ℂ) :=
  Solved ((D.along i).force D.f) ((D.along i).damp ∘ Prod.fst) Prod.snd D.radius x v

structure Chain (x : Trial X) (u v w : ℝ → ℂ) : Prop where
  first : D.read (initial D.up) x u
  second : D.read .middle (x.1,u 1) v
  third : D.read (initial (!D.up)) (x.1,v 1) w

structure Safe (x : Trial X) : Prop where
  hol : AnalyticAt ℂ D.finish x
  bound : ‖D.finish x‖ < D.radius
  runs : ∃ u v w,D.Chain x u v w ∧ w 1 = D.finish x
  unique : ∀ u v w,D.Chain x u v w → D.finish x = w 1

variable {x : Trial X} {y : P} {B : ℝ}

theorem safe [CompleteSpace X] (K : Kernel D.f y) (hr : D.radius = K.r) (hb : K.M*B ≤ 1/2)
    (hz : ‖x.2‖+3*(K.M*B) < K.r)
    (h : ∀ i,∀ᶠ t in 𝓝 x.1,(D.along i).Fits y K.r B t) : D.Safe x := by
  have h₀ := mul_nonneg K.bound.le (h .middle).self_of_nhds.cost.pos
  have run i z (hz : ‖z‖+K.M*B < K.r) :
      AnalyticAt ℂ (D.applyAt i) (x.1,z) ∧ ‖D.applyAt i (x.1,z)‖ ≤ ‖z‖+K.M*B ∧
      (∃ u,D.read i (x.1,z) u ∧ u 1 = D.applyAt i (x.1,z)) ∧
      ∀ u,D.read i (x.1,z) u → D.applyAt i (x.1,z) = u 1 := by
    unfold applyAt read
    rw [hr]
    obtain ⟨ha,hB,hu⟩ := Stage.transfer K (h i) hb hz
    exact ⟨ha,hB,hu,fun _ hu => ((h i).self_of_nhds.control K hb hz).endpoint hu⟩
  obtain ⟨ha,h₁,⟨u,hu,he⟩,hU⟩ := run (initial D.up) x.2 (by linarith)
  change ‖D.start x‖ ≤ _ at h₁
  change u 1 = D.start x at he
  obtain ⟨hb,h₂,⟨v,hv,hf⟩,hV⟩ := run .middle (D.start x) (by linarith)
  change ‖D.middle x‖ ≤ _ at h₂
  change v 1 = D.middle x at hf
  obtain ⟨hc,h₃,⟨w,hw,hg⟩,hW⟩ := run (initial (!D.up)) (D.middle x) (by linarith)
  change ‖D.finish x‖ ≤ _ at h₃
  have ht : AnalyticAt ℂ D.middle x := hb.comp_of_eq (analyticAt_fst.prod ha) rfl
  refine ⟨hc.comp_of_eq (analyticAt_fst.prod ht) rfl,by linarith,⟨u,v,w,⟨hu,by rwa [he],by rwa [hf]⟩,hg⟩,?_⟩
  intro u v w H
  have hu : D.start x = u 1 := hU _ H.first
  have hv : D.middle x = v 1 := hV _ (by rw [hu]; exact H.second)
  exact hW _ (by rw [hv]; exact H.third)

end Journey
end Hilbert16.Interior.Contour

