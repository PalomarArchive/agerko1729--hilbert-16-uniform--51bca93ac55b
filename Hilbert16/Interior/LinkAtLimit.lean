module

public import Hilbert16.Interior.LinkPacketEval
public import Hilbert16.Interior.LinkRead
public import Hilbert16.Insertion.Words

@[expose] public section

/-! # Reading germs by an alternative analytic endpoint near a limiting corner -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links
open Elimination Bridge
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z} {q : (Fin N → ℝ) →L[ℝ] X} {D : Transfer.RealForm Y Z}

theorem Packet.at_limit {f : X → Y} (h : Packet C q D f) {y : Y} {s : Y → ℝ}
    (hy : Tendsto (f ∘ arg C q) (near C X) (𝓝 y)) (hs : AnalyticAt ℝ s y) : Step C q (s ∘ f) := by
  obtain ⟨r,hr,hg⟩ := Metric.eventually_nhds_iff.mp hs.eventually_analyticAt
  exact h.eval (S := closedBall y (r/2)) isClosed_closedBall
    (fun _ hx => hg ((mem_closedBall.mp hx).trans_lt (half_lt_self hr)))
    (hy.eventually (closedBall_mem_nhds _ (half_pos hr)))

omit [FiniteDimensional ℝ X] in
theorem directions_agree {f g : X → ℝ} {U : Set X} (hu : IsOpen U) (h : EqOn f g U) (l : List X) :
    EqOn (directions f l) (directions g l) U := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro x hx
    have he : directions f l =ᶠ[𝓝 x] directions g l := (hu.eventually_mem hx).mono fun _ hw => ih hw
    exact DFunLike.congr_fun he.fderiv_eq v

theorem Displaced.read_on {f g : X → ℝ} {U : Set X} (hf : Displaced C q f)
    (hu : IsOpen U) (h : EqOn f g U) (hv : ∀ᶠ i in atTop, hits C q i ∈ U) (l : List X) :
    Reads C (directions g l ∘ q ∘ C.back) sourceRings := by
  refine (hf.read l).congr (eventually_bind.mpr ?_)
  filter_upwards [C.domain,hv] with i hi hh
  have he : q (C.back (C.box.atHit i)) ∈ U := by rw [C.hit,C.back_coords hi]; exact hh
  exact ((q.continuous.continuousAt.comp (C.analytic_back _).continuousAt).eventually
    (hu.eventually_mem he)).mono fun w hw => directions_agree hu h l hw

end Hilbert16.Interior.Links

