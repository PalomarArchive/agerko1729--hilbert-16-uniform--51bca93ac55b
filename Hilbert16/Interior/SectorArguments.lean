module

public import Hilbert16.Interior.SectorReading
public import Hilbert16.Transfer.Matched.Annulus

@[expose] public section

/-! # Ranges and holomorphy of the physical sector arguments -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z}
    {g : Y → Z} {z : Y → ℂ} {w : Point n Y}

def dataG (out : Bool) (g : Y → Z) (z : Y → ℂ) (w : Y × (Slot → ℂ)) : Sector.Root.Args Z :=
  (g w.1,w.2 .slow,if out then w.2 .stretch else 1,z w.1)
def dataH (out : Bool) (g : Y → Z) (z : Y → ℂ) (w : Y × (Slot → ℂ)) : Sector.Annulus.Args Z :=
  (dataG out g z w,if out then w.2 .stop else w.2 .start,if out then w.2 .drift else 0)

variable (out : Bool) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J J')
    (hz : AnalyticOnNhd ℂ z J) (hs : ∀ y∈J,‖z y‖ < 2)

include hg hz in
lemma dataG_hol : AnalyticOnNhd ℂ (dataG out g z) (J ×ˢ (cube D).closed) := by
  intro w hw
  have hu := (hg _ hw.1).comp_of_eq (analyticAt_fst (p:=w)) rfl
  have hv := (hz _ hw.1).comp_of_eq (analyticAt_fst (p:=w)) rfl
  cases out
  · exact hu.prod ((project_hol .slow w).prod (analyticAt_const.prod hv))
  exact hu.prod ((project_hol .slow w).prod ((project_hol .stretch w).prod hv))

include hg hz in
lemma dataH_hol : AnalyticOnNhd ℂ (dataH out g z) (J ×ˢ (cube D).closed) := by
  intro w hw
  have hu := dataG_hol out hg hz w hw
  cases out
  · exact hu.prod ((project_hol .start w).prod analyticAt_const)
  exact hu.prod ((project_hol .stop w).prod (project_hol .drift w))

include hm hs in
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma dataG_mem : MapsTo (dataG out g z) (J ×ˢ (cube D).closed) (Sector.Root.box J') := by
  intro w hw
  have h₁ : ‖w.2 .slow‖ ≤ 1 := mem_closedBall_zero_iff.mp (hw.2 .slow)
  have h₂ : ‖w.2 .stretch - 1‖ ≤ 1/4 := by
    have he := mem_closedBall.mp (hw.2 .stretch)
    rwa [dist_eq_norm] at he
  have h₃ := abs_norm_sub_norm_le (w.2 .stretch) 1
  rw [norm_one,abs_le] at h₃
  refine ⟨hm hw.1,h₁.trans_lt one_lt_two,?_,?_,hs _ hw.1⟩ <;> cases out <;> simp only [dataG,Bool.false_eq_true,↓reduceIte,norm_one] <;> linarith

include hm hs in
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
lemma dataH_mem (W : Sector.Annulus.Grid) : MapsTo (dataH out g z) (J ×ˢ (cube D).closed) (Sector.Annulus.box J' W) := by
  intro w hw
  have h₁ : ‖w.2 .start‖ ≤ 1 := mem_closedBall_zero_iff.mp (hw.2 .start)
  have h₂ : ‖w.2 .stop‖ ≤ 1 := mem_closedBall_zero_iff.mp (hw.2 .stop)
  have h₃ : ‖w.2 .drift‖ ≤ 1 := mem_closedBall_zero_iff.mp (hw.2 .drift)
  have hp := Sector.Annulus.spacious W
  refine ⟨dataG_mem out hm hs hw,mem_ball_zero_iff.mpr ?_,mem_ball_zero_iff.mpr ?_⟩ <;>
    cases out <;> simp only [dataH,Bool.false_eq_true,↓reduceIte,norm_zero] <;> linarith

end Gauge
end Canvas
end Hilbert16.Flags.Layout
