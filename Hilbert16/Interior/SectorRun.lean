module

public import Hilbert16.Interior.SectorBranch
public import Hilbert16.Interior.SectorRecipes
public import Hilbert16.Interior.SectorPassive

@[expose] public section

/-! # Common parameter space for both holomorphic contours -/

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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {j k : ℕ}
  {ξ : Y → X × Contour.Amps j} {z : Y → ℂ}

open Contour (Journey Amps Input Phase)
variable (ξ) (z) (F : Journey (Input X j) X (Amps j)) {d : ℝ}

def input (w : Point n Y) : Input X j := ((ξ w.2).1,(ξ w.2).2,G.site w)
def base (y : Y) : Phase X (Amps j) := ((ξ y).1,(ξ y).2,G.delta y)
def pack (w : Contour.Site × Y) : Contour.Trial (Input X j) := (((ξ w.2).1,(ξ w.2).2,w.1),z w.2)
def run := F.finish ∘ pack ξ z

variable {ξ z} (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)

include hξ in
theorem base_hol : AnalyticOnNhd ℂ (G.base ξ) J := fun _ hy =>
  (analyticAt_fst.comp (hξ _ hy)).prod ((analyticAt_snd.comp (hξ _ hy)).prod (G.hol _ hy))

include hξ hz in
lemma pack_hol {u : Contour.Site × Y} (hu : u.2 ∈ J) : AnalyticAt ℂ (pack ξ z) u := by
  have hp := (hξ _ hu).comp (analyticAt_snd (p:=u))
  exact ((analyticAt_fst.comp hp).prod ((analyticAt_snd.comp hp).prod analyticAt_fst)).prod ((hz _ hu).comp analyticAt_snd)

theorem safe (hC : 0 < C) (hQ : D.t=0 → 2*max 1 b < D.u) (hF : Contour.Transfers F C b d x)
    (h : ∀ y∈J,dist (ξ y).1 x < d ∧ ‖(ξ y).2‖ < d ∧ ‖z y‖ < d) :
    ∀ᶠ w in G.air,F.Safe (G.input ξ w,z w.2) := by
  have hv := G.flight
  filter_upwards [hv.plane,hv.admissible hC (fun ht => by linarith [hQ ht,le_max_left 1 b]),
    hv.far (b:=b) (fun ht => by linarith [hQ ht,le_max_right 1 b])] with w hw hs ht
  obtain ⟨h₁,h₂,h₃⟩ := h _ hw.ord
  exact hF _ _ ⟨hs,ht,h₁,h₂⟩ h₃

include hξ hz in
theorem bounded (h : ∀ᶠ w in G.air,F.Safe (G.input ξ w,z w.2)) : G.Bounded (run ξ z F) := by
  refine ⟨F.radius,?_⟩
  filter_upwards [G.flight.plane,h] with w hw hs
  exact ⟨hs.hol.comp_of_eq (pack_hol hξ hz hw.ord) rfl,hs.bound.le⟩

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma input_over {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] (S : Set T) (w : Point n Y) (x : T) :
    (G.over S).input (ξ ∘ Prod.fst) (attach w x) = G.input ξ w := rfl

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma base_over {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] (S : Set T) (y : Y) (x : T) :
    (G.over S).base (ξ ∘ Prod.fst) (y,x) = G.base ξ y := rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
