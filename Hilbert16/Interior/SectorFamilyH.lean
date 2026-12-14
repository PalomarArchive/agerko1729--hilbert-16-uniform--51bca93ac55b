module

public import Hilbert16.Interior.SectorFrozen
public import Hilbert16.Interior.SectorRegularH
public import Hilbert16.Interior.SectorFamilyG

@[expose] public section

/-! # The full tree of a separated annular transfer -/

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
  {ξ : Y → (X × Contour.Amps k) × Contour.Amps j} {z : Y → ℂ}


open Contour.Added
variable {S : Profile k} {E : Profile j} {β : Amplitudes j} {U : Assigned S E β}
    {φ : Contour.Phase (X × Contour.Amps k) (Contour.Amps j) → ℂ} (F : Source U x φ) {R d : ℝ}
variable [l.NeBot] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hm : Contour.Margin E β C b) (hk : 1+2*U.G.s*U.G.K ≤ U.G.s*C)
    (hb : 8*max 1 U.G.reach ≤ b) (hc : 0 < C)
    (ht : D.t=0 → 2*b < D.u) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.H C S E β φ R) C b d (x,0))
    (hξ : AnalyticOnNhd ℂ ξ J) (hz : AnalyticOnNhd ℂ z J)
    (hp : ∀ y∈J,NearH F d (G.flat ξ y) (z y))
    (ho : IsOpen J)
include hm hk hb hc ht hr hd hF hξ hz hp ho

theorem freezing_familyH [CompleteSpace X] :
    ∃ T : Tree n Y (n+1), T.root = G.endpt (run ξ z (Contour.H C S E β φ R)) ∧
      T.centerValue = G.leadingH F true ξ z 0 ∧ L.Family bg J T ∧ L.SideTree bg J T le_rfl ∧
      ∃ M,L.FreezingOnTree M bg J T le_rfl := by
  obtain ⟨P,hP,hB⟩ := G.matching_book U.G.s
  have hv := G.safeH F hb hc ht hd hF hp
  have hu := G.regularH F hm hk hb hc ht hr hp
  have hl := G.centreH_limit F hm hk hb hc ht hr hd hF hξ hz hp
  have hf : D.t=0 → 2*max 1 b < D.u := fun h => by
    rw [max_eq_right (by linarith [le_max_left 1 U.G.reach])]
    exact ht h
  refine release U.G.pos hB (G.bounded _ hξ hz (hv.mono fun _ h => h.1))
    (fun i hi M hM => G.transfer_freezing _ ho hc hf hF hξ hz
      (fun y hy => ⟨(hp y hy).param,(hp y hy).active,(hp y hy).state⟩) (fun A h => hB (hM A h)) hi) hl ?_ (G.boundsH F hm hk hb hc ht hr hd hF hp)
  have hE := G.equalH F hm hk hb hc ht hr hd hF hp
  have hT e i : P.Track (G.signed e) (fun w => msolH F e (κ D w) (G.input ξ w) (z w.2) i)
      r.isLt.le (G.leadingH F e ξ z i) := by
    refine G.coefficientsH F hP (fun h => by linarith [ht h,le_max_left 1 U.G.reach]) hξ
      (fun _ h => (hp _ h).mem) hz e ho (fun _ h => unit_bound F.D.pos hr hd (hp _ h).state) ?_ i ?_
    · intro y hy out t hl
      have h := hp y hy
      exact ((G.anchor ht hy e).nearH hb hc hk hm (G.small _ hy) h.mem h.slow h.fast out).small t hl
    have hW := G.flight.escapes.approach.windowH (x:=G.input ξ) F i
    filter_upwards [hu.filter_mono (G.signed_le e),hW.filter_mono (G.signed_le e),G.sign e] with w h₁ h₂ h₃
    rw [h₃] at h₁
    exact ⟨_,fun out => h₁.mstable out i h₂.1 h₂.2⟩
  refine G.signed_terms (H:=fun e => G.outputH F e ξ z) (g:=fun e => G.leadingH F e ξ z 0)
    ?_ (fun e i _ => G.shiftH F hP e i (hT e i)) hE
  exact fun e => (hT e 0).congr (.of_forall fun w => by simp [outputH,mcoeffH])

theorem familyH [CompleteSpace X] :
    ∃ T : Tree n Y (n+1), T.root = G.endpt (run ξ z (Contour.H C S E β φ R)) ∧
      T.centerValue = G.leadingH F true ξ z 0 ∧ L.Family bg J T ∧ L.SideTree bg J T le_rfl := by
  obtain ⟨T,he,hc,hu,hs,_⟩ := G.freezing_familyH F hm hk hb hc ht hr hd hF hξ hz hp ho
  exact ⟨T,he,hc,hu,hs⟩

end Gauge
end Canvas
end Hilbert16.Flags.Layout
