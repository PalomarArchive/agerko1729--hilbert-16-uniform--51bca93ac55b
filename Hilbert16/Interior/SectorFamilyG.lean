module

public import Hilbert16.Interior.SectorFrozen
public import Hilbert16.Interior.SectorRegularG

@[expose] public section

/-! # The full tree of a separated simple-root transfer -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {j k : ℕ}
  {ξ : Y → X × Contour.Amps j} {z : Y → ℂ}

open Sector.Root
variable {U : Mesh (Fin j)} {φ : Contour.Phase X (Contour.Amps j) → ℂ} (F : Source U x φ)
    {E : Profile j} {up : Bool} {R d : ℝ}

lemma unit_bound {u : ℂ} {R d ρ : ℝ} (hρ : 0 < ρ) (hr : R ≤ ρ/8) (hd : d ≤ R) (h : ‖u‖ < d) :
    ‖u/(ρ:ℂ)‖ ≤ 1/8 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hρ.le,div_le_iff₀ hρ]
  linarith

variable [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hm : Contour.Assigned E up U) (hb : 8 ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.G C E up φ R) C b d x)
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearG F E d (G.base ξ y) (z y))
    (ho : IsOpen J)
include hm hb hc ht hr hd hF hξ hz hp ho

theorem freezing_familyG [CompleteSpace X] :
    ∃ T : Tree n Y (n+1), T.root = G.endpt (run ξ z (Contour.G C E up φ R)) ∧
      T.centerValue = G.leadingG F up true ξ z 0 ∧ L.Family bg J T ∧ L.SideTree bg J T le_rfl ∧
      ∃ M,L.FreezingOnTree M bg J T le_rfl := by
  obtain ⟨P,hP,hB⟩ := G.matching_book U.s
  have hv := G.safeG F hb hc ht hd hF hp
  have hu := G.regularG F hm hb hc ht hr hp
  have hl := G.centreG_limit F hm hb hc ht hr hd hF hξ hp
  have hf : D.t=0 → 2*max 1 b < D.u := fun h => by
    rw [max_eq_right (by linarith)]
    exact ht h
  refine release one_pos hB (G.bounded _ hξ hz (hv.mono fun _ h => h.1))
    (fun i hi M hM => G.transfer_freezing _ ho hc hf hF hξ hz
      (fun y hy => ⟨(hp y hy).param,(hp y hy).active,(hp y hy).state⟩) (fun A h => hB (hM A h)) hi) hl ?_ (G.boundsG F hm hb hc ht hr hd hF hp)
  have hE := G.equalG F hm hb hc ht hr hd hF hp
  have hT e k : P.Track (G.signed e) (G.outputG F up e ξ z k) r.isLt.le (G.leadingG F up e ξ z k) := by
    refine G.coefficientsG F hP (fun h => by linarith [ht h]) hξ (fun _ h => (hp _ h).mem) hz up e ho
      (fun _ h => (unit_bound F.D.pos hr hd (hp _ h).state).trans_lt (by norm_num)) ?_ ?_ k
    · intro y hy t hl
      have h := hp y hy
      exact (((G.anchor ht hy e).nearG hb hc (G.small _ hy) hm h.mem h.feed up).small _ (LogCircle.rim_size hl)).trans (by norm_num)
    have hW := G.flight.escapes.approach.windowG (x:=G.input ξ) F
    filter_upwards [hu.filter_mono (G.signed_le e),hW.filter_mono (G.signed_le e),G.sign e] with w h₁ h₂ h₃
    rw [h₃] at h₁
    exact h₁.mnear h₂ up
  exact G.signed_terms (g:=fun e => G.leadingG F up e ξ z 0) (fun e => hT e 0) (fun e j _ => (hT e j).shift) hE

theorem familyG [CompleteSpace X] :
    ∃ T : Tree n Y (n+1), T.root = G.endpt (run ξ z (Contour.G C E up φ R)) ∧
      T.centerValue = G.leadingG F up true ξ z 0 ∧ L.Family bg J T ∧ L.SideTree bg J T le_rfl := by
  obtain ⟨T,he,hc,hu,hs,_⟩ := G.freezing_familyG F hm hb hc ht hr hd hF hξ hz hp ho
  exact ⟨T,he,hc,hu,hs⟩

end Gauge
end Canvas
end Hilbert16.Flags.Layout
