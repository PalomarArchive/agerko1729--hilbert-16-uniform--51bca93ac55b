module

public import Hilbert16.Interior.LinkActionKey
public import Hilbert16.Interior.LinkActionTransmit
public import Hilbert16.Interior.LinkActionStage

@[expose] public section

/-! # Ordinary variables of the straightened transfers -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
open Transfer (RealForm)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n m N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} (A : Keys C q)

namespace Keys
include A

theorem coord : Packet C q (coordinates Q) ordinary := by
  have ht := (limit_hits C q A.limit).fst_nhds.norm.eventually_lt_const (lt_add_one ‖A.value.1‖)
  exact Packet.linear (q := q) (ordinary : Point Q n →L[ℝ] Q) (ht.mono fun _ h => h.le)

theorem amp (i : Fin n) : Step C q (fun x => x.1.2.1 i) := A.packet.map (U := fun x : Ordinary Q n => x.2.1 i)
  (fun _ => analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i)

theorem delta : Step C q (fun x => (Y x).2) := A.packet.map (U := fun x : Ordinary Q n => x.2.2.1)
  (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))

theorem initial : Step C q Prod.snd := A.packet.map (U := fun x : Ordinary Q n => x.2.2.2)
  (fun _ => analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))

theorem ratio (h : Step C q (fun x => L x/lower x)) : Packet C q plane Y :=
  h.packet.prod A.delta.packet

abbrev spaceT (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  ((space Q n).prod RealForm.scalar).prod RealForm.scalar

set_option maxHeartbeats 600000 in
theorem full (h : Packet C q plane Y) (hl : Step C q L) : Packet C q (spaceT Q n) target := by
  have ha : Packet C q (RealForm.scalar.pi (Fin n)) (fun x => x.1.2.1) :=
    Packet.pi (fun i => A.amp i)
  have hg := A.coord.prod (ha.prod h)
  have he := (hg.prod hl.packet).prod A.initial.packet
  unfold spaceT space
  exact he.congr (Eventually.of_forall fun _ => rfl)

theorem stageG {ε u d : ℝ} (E : Profile n) (up : Bool) (hr : Relative C q Y ε)
    (hu : u ∈ Time) (hv : u+d ∈ Time) : Packet C q (space Q n) (partG E up u d) := by
  have ha := hr.transmit E up (weights E up) hu hv (a := fun x => x.1.2.1) A.amp
  have hh := hr.part (d := d) (base_pos up hu hv)
  exact A.coord.prod (ha.prod hh)

end Keys
namespace Keys
variable {q : (Fin N → ℝ) →L[ℝ] Wide Q m n} (B : Keys C q)
include B

theorem base : Packet C q (coordinates Q) (fun x => x.1.1.1) := by
  let v : Wide Q m n →L[ℝ] Q := (ContinuousLinearMap.fst ℝ _ _).comp ordinary
  have ht := (limit_hits C q B.limit).fst_nhds.fst_nhds.norm.eventually_lt_const (lt_add_one ‖B.value.1.1‖)
  exact Packet.linear v (ht.mono fun _ h => h.le)

theorem slow (i : Fin m) : Step C q (fun x => x.1.1.2 i) :=
  B.packet.map (U := fun x : Ordinary (Q × Amplitudes m) n => x.1.2 i)
    (fun _ => analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) i)

theorem stageH {ε u d : ℝ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {f : KernelArg (Q × Amplitudes m) n → ℝ} (hr : Relative C q Y ε)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hu : u ∈ Time) (hv : u+d ∈ Time)
    (hs : Step C q (fun x => pathH S E β f x u)) :
    Packet C q (param (space Q m) n) (partH S E β f u d) := by
  have ha := hr.transmit S true (weights S true) hu hv (a := fun x => x.1.1.2) B.slow
  have hb : Packet C q (RealForm.scalar.pi (Fin n)) (fun x => cutH E β x u d) :=
    (hr.fast E β L T hu hv (a := fun x => x.1.2.1) B.amp).congr
      (.of_forall fun _ => (shifted E β _ u d).symm)
  exact (B.base.prod (ha.prod (hr.part hu.1))).prod (hb.prod hs.packet)

end Keys
end Hilbert16.Interior.Links.Action
