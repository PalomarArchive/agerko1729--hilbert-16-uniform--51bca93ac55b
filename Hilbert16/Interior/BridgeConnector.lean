module

public import Hilbert16.Interior.BridgeGraph
public import Hilbert16.Interior.BridgeLog

@[expose] public section

/-! # Connector equations use only structural functions -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Connector
variable {P X Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {d : ℕ} {U : Set X} {p : X → Coeff d} {q : X → Plane} {r : X → ℝ}

theorem Code.pow (h : Code T U r) (k : ℕ) : Code T U (fun x => r x ^ k) := by
  induction k with
  | zero => simpa using (Code.const (T := T) (U := U) (1:ℝ))
  | succ k hk => simpa only [pow_succ] using hk.mul h

theorem Code.sqrt (h : Code T U r) (hp : ∀ x ∈ U, 0 < r x) : Code T U (fun x => Real.sqrt (r x)) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (Code.power _).comp h hp

theorem Code.val (h : Code T U p) (hq : Code T U q) : Code T U (fun x => Connector.val (p x) (q x)) :=
  Code.sum _ fun i _ => ((h.proj i).mul (hq.fst.pow _)).mul (hq.snd.pow _)

theorem Code.expand (h : Code T U p) (hq : Code T U q) (hr : Code T U r) :
    Code T U (fun x => Connector.expand (p x) (q x) (r x)) := by
  apply Code.pi
  intro j
  apply Code.sum
  intro i _
  exact ((h.proj i).mul (((Code.const _).mul (hq.fst.pow _)).mul (hr.sq.pow _))).mul
    (((Code.const _).mul (hq.snd.pow _)).mul (hr.pow _))

theorem Code.normalize {p : X → Data d} (h : Code T U p) (hq : Code T U q) (hr : Code T U r)
    (hn : ∀ x ∈ U, Connector.val (p x).1 (q x) ≠ 0) :
    Code T U (fun x => Connector.normalize (p x) (q x) (r x)) :=
  ((((h.fst.val hq).inv hn).smul (h.fst.expand hq hr)).sub (.const _)).pair
    ((hr.div (h.fst.val hq) hn).smul (h.snd.expand hq hr))

variable (A : Connector.Transfer d) (pr : P →L[ℝ] Data d) (l : Label)
open Assembly

theorem connector_endpoint : Formula (Metric.ball 0 (A.radius/2)) (fun w : Data d => A.z ((w,0),1)) := by
  apply Code.compact Metric.isOpen_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
  intro w hw
  have he : ‖w‖ ≤ A.radius/2 := by simpa using Metric.closure_ball_subset_closedBall hw
  have hp : ‖(w,(0:ℝ))‖ < A.radius := by
    rw [Prod.norm_def, norm_zero]
    exact max_lt (he.trans_lt (half_lt_self A.pos)) A.pos
  exact (A.analytic _ hp 1 (right_mem_Icc.mpr zero_le_one)).comp_of_eq
    ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl

theorem connector_margins : Margins (connectorDom (Z := Z) A pr l) := by
  have hc : Margins (coeffBox A) := Margins.all fun i =>
    Margins.whole.restrict ((Code.const _).sub (Code.linear (proj i)).sq)
  have hk (U : Set (CArgs P Z d)) : Formula U (params pr l) := .linear _
  dsimp only [connectorDom]
  apply Margins.restrict _ ((hk _).snd.snd.fst.sub (hk _).snd.fst.fst)
  apply Margins.restrict _ ((hk _).fst.fst.val (hk _).snd.fst)
  exact hc.pull Code.second.snd.fst

theorem written_connector : Written T (connector (Z := Z) A pr l) := by
  let U := (connectorDom (Z := Z) A pr l).U
  have h (w) (hw : w ∈ U) := (mem_connectorDom A pr l w).mp hw
  have k : Formula U (params pr l) := .linear _
  have hr := (k.snd.snd.fst.sub k.snd.fst.fst).sqrt (fun w hw => sub_pos.mpr (h w hw).2.2)
  have hv := k.fst.normalize k.snd.fst hr (fun w hw => (h w hw).2.1.ne')
  have hz : Formula U (fun w => w.2.2) := Code.second.snd
  have he := (connector_endpoint A).comp hz.fst (fun w hw => by simpa using (h w hw).1)
  have hc := (hz.sub (hv.pair (hr.pair (.const (0:Z))))).pair
    ((k.snd.fst.snd.add (hz.snd.fst.mul he)).sub k.snd.snd.snd)
  exact ⟨hc.widen (empty_subset T),connector_margins A pr l⟩

end Hilbert16.Interior.Bridge

