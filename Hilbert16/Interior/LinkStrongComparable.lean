module

public import Hilbert16.Flags.Displaced
public import Hilbert16.Transfer.Side.Comparable
public import Hilbert16.Interior.LinkCluster

@[expose] public section

/-! # Independent displacements of comparable-rate transfers -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {r : Fin (n+1)}
  {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} {F : Cluster.Family M J}

def shiftCluster (F : Cluster.Family M J) : Cluster.Family M (shiftDomain n J) :=
  F.reindex (shiftDomain_open F.openJ) (fun x _ => analytic_shiftOrd x) (fun _ h => h.2)

namespace Comparable
variable (P : Comparable V F)

def shift : Comparable V.shift (shiftCluster F) where
  D := P.D.shift P.ρ
  E := P.E.shift 0
  ρ := P.ρ
  rate := P.rate
  R := P.R
  admits := ⟨P.admits.letters,P.admits.positive⟩

theorem shift_value : P.shift.value = P.value ∘ shiftPoint := by
  funext x
  change F.endpt (((P.E.shift 0).low r x / (P.D.shift P.ρ).high r P.ρ x,
    (P.D.shift P.ρ).high r P.ρ x),shiftOrd x.2) = _
  rw [P.E.shift_low,P.D.shift_high]
  rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {y : Y}

theorem strong (hj : J ∈ 𝓝 y) : L.Displaced bg y P.value P.base := by
  obtain ⟨D,hd,hc,hg,hsd⟩ := P.shift.side_family
  exact ⟨D,⟨_,shiftDomain_mem hj,hg.development hsd,hg.clean⟩,EventuallyEq.of_eq (hd.trans P.shift_value),EventuallyEq.of_eq hc⟩

end Comparable
end Hilbert16.Flags.Layout

