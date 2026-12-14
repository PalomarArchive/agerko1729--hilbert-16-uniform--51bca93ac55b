module

public import Hilbert16.Interior.SectorAssign

@[expose] public section

/-! # Coordinate discs for simultaneous substitution -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

variable {I : Type} [Fintype I]

structure Disc (I : Type) where
  origin : I → ℂ
  radius : I → ℝ
  pos : ∀ i,0 < radius i

namespace Disc
variable (D : Disc I) (i : I) (s : Finset I)

def closed : Set (I → ℂ) := {x | ∀ i,x i ∈ closedBall (D.origin i) (D.radius i)}
def within : Set (I → ℂ) := {x | ∀ i,x i ∈ ball (D.origin i) (D.radius i)}
def blend (s : Finset I) (u v : I → ℂ) (i : I) := if i ∈ s then u i else v i
def patch (i : I) (w : (Y × (I → ℂ)) × ℂ) := (w.1.1,update w.1.2 i w.2)

omit [Fintype I] in
lemma centre : D.origin ∈ D.within := fun i => mem_ball_self (D.pos i)
omit [Fintype I] in
lemma incl : D.within ⊆ D.closed := fun _ h i => ball_subset_closedBall (h i)
omit [Fintype I] in
lemma mixed {u v : I → ℂ} (hu : u ∈ D.closed) (hv : v ∈ D.closed) : blend s u v ∈ D.closed := by
  intro i; unfold blend; split; exact hu i; exact hv i
omit [Fintype I] in
lemma updated {v : I → ℂ} (hv : v ∈ D.closed) {z : ℂ} (hz : z ∈ closedBall (D.origin i) (D.radius i)) :
    update v i z ∈ D.closed := by
  intro j
  by_cases h : j = i
  · subst j; simpa using hz
  simpa [h] using hv j

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma blend_hol {u v : Y → I → ℂ} {y : Y} (hu : AnalyticAt ℂ u y) (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun w => blend s (u w) (v w)) y := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases h : j ∈ s
  · simpa only [blend,h,↓reduceIte] using analyticAt_pi_iff.mp hu j
  simpa only [blend,h,↓reduceIte] using analyticAt_pi_iff.mp hv j

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma update_hol {u : Y → I → ℂ} {v : Y → ℂ} {y : Y} (hu : AnalyticAt ℂ u y) (hv : AnalyticAt ℂ v y) :
    AnalyticAt ℂ (fun w => update (u w) i (v w)) y := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j; simpa using hv
  simpa [h] using analyticAt_pi_iff.mp hu j

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma patch_hol (w : (Y × (I → ℂ)) × ℂ) : AnalyticAt ℂ (patch i) w :=
  (analyticAt_fst.comp analyticAt_fst).prod (update_hol i (analyticAt_snd.comp analyticAt_fst) analyticAt_snd)

omit [Fintype I] in
lemma blend_insert (u v : I → ℂ) : blend s u (update v i (u i)) = blend (insert i s) u v := by
  ext j; by_cases h : j = i <;> simp [blend,h]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [Fintype I] in
lemma patch_map : Tendsto (Prod.map id (patch i))
    (thicken (thicken a D.closed) (sphere (D.origin i) (D.radius i))) (thicken a D.closed) := by
  refine tendsto_def.mpr fun U hU => thicken_iff.mpr (thicken_iff.mpr ?_)
  filter_upwards [thicken_iff.mp hU] with w hw v hv z hz
  exact hw _ (D.updated i hv (sphere_subset_closedBall hz))

end Disc
end Canvas
end Hilbert16.Flags.Layout
