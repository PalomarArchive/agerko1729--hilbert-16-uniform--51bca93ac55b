module

public import Hilbert16.Interior.LinkActionSlice
public import Hilbert16.Interior.LinkPacketEval
public import Hilbert16.Interior.LinkExponential

@[expose] public section

/-! # Transmitting endpoint amplitudes on a finite relative action span -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z} {q : (Fin N → ℝ) →L[ℝ] X}
  {b : X → Plane} {ε u d : ℝ}

def strip (ε : ℝ) : Set Plane := {y | 0 ≤ y.1 ∧ |y.2| ≤ ε}

theorem closed_strip : IsClosed (strip ε) := (isClosed_le continuous_const continuous_fst).inter
  (isClosed_le continuous_snd.abs continuous_const)

structure Relative (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] X) (b : X → Plane) (ε : ℝ) : Prop where
  small : ε < 1/2
  packet : Packet C q plane b
  inside : ∀ᶠ v in near C X, b (arg C q v) ∈ strip ε

namespace Relative
variable (h : Relative C q b ε)
include h

theorem read (v : Plane → ℝ) (hv : ∀ y, Region y → AnalyticAt ℝ v y) : Step C q (v ∘ b) :=
  h.packet.eval closed_strip (fun y hy => hv y ⟨hy.1,hy.2.trans_lt h.small⟩) h.inside

theorem part (hu : 0 ≤ u) : Packet C q plane (fun x => cut (b x) u d) := by
  have ha := h.read (fun y => (cut y u d).1) (fun _ hy => analyticAt_fst.comp (hy.analytic_cut hu))
  have hb := h.read (fun y => (cut y u d).2) (fun _ hy => analyticAt_snd.comp (hy.analytic_cut hu))
  exact ha.packet.prod hb.packet

variable {n : ℕ} (E : Profile n) (up : Bool) (β : Amplitudes n) {a : X → Amplitudes n}

theorem transmit (hu : u ∈ Time) (hv : u+d ∈ Time) (ha : ∀ i, Step C q (fun x => a x i)) :
    Packet C q (Transfer.RealForm.scalar.pi (Fin n)) (fun x => Action.transmit E up β (a x) (b x) u d) := by
  apply Packet.pi
  intro i
  let t := u+d*start (E.endAt i)
  have ht : t ∈ Time := by cases he : E.endAt i <;> simp [t,start,he,hu,hv]
  let v := fun y => power (inner up (E.endAt i)) (β i) y (side up t)
  have hf (y : Plane) (hy : Region y) : AnalyticAt ℝ v y := by
    have hg := analyticAt_pi_iff.mp (analytic_values E up β (y := id) analyticAt_id hy (a := fun _ => 1)
      analyticAt_const (s := fun _ => t) analyticAt_const ht) i
    simpa only [values,id_eq,Pi.one_apply,one_mul] using hg
  exact (ha i).mul (h.read v hf)

theorem fast (v : X →L[ℝ] ℝ) (T : Bridge.Clock C (v ∘ q ∘ C.back)) (hu : u ∈ Time)
    (hv : u+d ∈ Time) (ha : ∀ i, Step C q (fun x => a x i)) :
    Packet C q (Transfer.RealForm.scalar.pi (Fin n))
      (fun x => Action.transmit E true β ((four E).cut (a x) (v x) u d) (b x) u d) := by
  refine h.transmit E true β hu hv fun i => ?_
  let t := if E.endAt i then u else u+d
  have ht : t ∈ Time := by dsimp [t]; split <;> assumption
  let c := (four E).r i*side (E.endAt i) t
  have hc : 0 ≤ c := mul_nonneg ((four E).positive i).le (side_time _ ht).1
  refine ((ha i).mul (transmission v T hc)).congr (.of_forall fun x => ?_)
  change _*Real.exp (-(c*v (arg C q x))) = _*Real.exp (-((four E).r i*v (arg C q x))*side (E.endAt i) t)
  congr 2
  unfold c
  ring

end Relative
end Hilbert16.Interior.Links.Action

