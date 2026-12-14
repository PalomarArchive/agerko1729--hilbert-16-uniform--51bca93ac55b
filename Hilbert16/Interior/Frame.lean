module

public import Hilbert16.Interior.Graph

@[expose] public section

/-! # Scalar transfers with analytic time and state coordinates -/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable (P Q Z : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Slots where
  put : Q × ℝ →L[ℝ] Z
  get : Z →L[ℝ] Q × ℝ
  undo : LeftInverse get put

structure Frame where
  region : Domain (P × Plane)
  t : P × Plane → ℝ
  z : P × Plane → ℝ
  analytic_t : AnalyticOnNhd ℝ t region.U
  analytic_z : AnalyticOnNhd ℝ z region.U

variable {P Q Z}

namespace Frame

variable (D : Frame P)

def time (p : P) (q : Plane) := D.t (p,q)
def state (p : P) (q : Plane) := D.z (p,q)

def times (w : P × Ends) : P × Plane := (w.1,D.time w.1 w.2.1,D.time w.1 w.2.2)

def start (w : P × Ends) := (w.1,w.2.1)
def finish (w : P × Ends) := (w.1,w.2.2)

theorem analytic_start (w : P × Ends) : AnalyticAt ℝ start w :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
theorem analytic_finish (w : P × Ends) : AnalyticAt ℝ finish w :=
  analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)

def pair := both (D.region.pull start analytic_start) (D.region.pull finish analytic_finish)

theorem mem_pair (w : P × Ends) : w ∈ D.pair.U ↔ start w ∈ D.region.U ∧ finish w ∈ D.region.U :=
  mem_both _ _ _

theorem analytic_times : AnalyticOnNhd ℝ D.times D.pair.U := by
  intro w hw
  obtain ⟨hx,hy⟩ := (D.mem_pair w).mp hw
  exact analyticAt_fst.prod (((D.analytic_t _ hx).comp (analytic_start w)).prod
    ((D.analytic_t _ hy).comp (analytic_finish w)))

def length (p : P) (e : Ends) := D.time p e.2 - D.time p e.1

def base := D.pair.restrict (fun w => D.length w.1 w.2) (fun w hw =>
  (analyticAt_snd.comp (analyticAt_snd.comp (D.analytic_times w hw))).sub
    (analyticAt_fst.comp (analyticAt_snd.comp (D.analytic_times w hw))))

theorem mem_base (p : P) (e : Ends) : (p,e) ∈ D.base.U ↔
    (p,e.1) ∈ D.region.U ∧ (p,e.2) ∈ D.region.U ∧ 0 < D.length p e := by
  change ((p,e) ∈ D.pair.U ∧ 0 < D.length p e) ↔ _
  rw [mem_pair,and_assoc]
  rfl

def speed (p : P) (V : Plane → Plane) (q : Plane) := fderiv ℝ (D.time p) q (V q)

structure Regular (p : P) (V : Plane → Plane) (U : Set Plane) : Prop where
  open_U : IsOpen U
  sub : ∀ q ∈ U, (p,q) ∈ D.region.U
  av : AnalyticOnNhd ℝ V U
  inc : ∀ q ∈ U, 0 < D.speed p V q
  transverse : ∀ q ∈ U, ∃ v, fderiv ℝ (D.time p) q v = 0 ∧ fderiv ℝ (D.state p) q v ≠ 0

variable {D} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem Regular.time (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.time p) U :=
  fun _ hx => (D.analytic_t _ (h.sub _ hx)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem Regular.state (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.state p) U :=
  fun _ hx => (D.analytic_z _ (h.sub _ hx)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem Regular.speed (h : D.Regular p V U) : AnalyticOnNhd ℝ (D.speed p V) U :=
  fun _ hx => analytic_bilin (ContinuousLinearMap.apply ℝ ℝ) (h.av _ hx) (h.time _ hx).fderiv

theorem Regular.positive (h : D.Regular p V U) (hrun : Surface.Runs V U x y) :
    0 < D.length p (x,y) := by
  obtain ⟨T,γ,hT,rfl,rfl,hγ⟩ := hrun
  have hd (s) (hs : s ∈ Icc 0 T) : HasDerivAt (D.time p ∘ γ) (D.speed p V (γ s)) s :=
    (h.time _ (hγ s hs).2).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hγ s hs).1
  have hm : StrictMonoOn (D.time p ∘ γ) (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).deriv.symm ▸ h.inc _ (hγ s (interior_subset hs)).2)
  exact sub_pos.mpr (hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT)

theorem Regular.base (h : D.Regular p V U) (hrun : Surface.Runs V U x y) : (p,x,y) ∈ D.base.U :=
  (D.mem_base _ _).mpr ⟨h.sub _ hrun.start,h.sub _ hrun.stop,h.positive hrun⟩

variable (D)

def clock (p : P) (e : Ends) (q : Plane) := (D.time p q - D.time p e.1) / D.length p e

def args (g : P × Plane → Q) (w : P × Ends) := (g (D.times w),D.z (start w))

structure Transfer (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  coeff : P × Plane → Q
  analytic_coeff : ∀ w ∈ D.base.U, AnalyticAt ℝ coeff (D.times w)
  F : Q × Plane → ℝ
  dom : Domain (Q × ℝ)
  solves : dom.U ⊆ valid F

variable {D}

def Transfer.graph (R : D.Transfer Q) (S : Slots Q Z) : Graph P Z Q where
  field := R.F
  dom := R.dom
  solves := R.solves
  base := D.base
  value w := S.put (D.args R.coeff w)
  read := S.get
  out w := D.z (finish w)
  analytic_value w hw := (S.put.analyticAt _).comp
    (((R.analytic_coeff w hw).comp (D.analytic_times _ hw.1)).prod
      ((D.analytic_z _ ((D.mem_pair _).mp hw.1).1).comp (analytic_start w)))
  analytic_out w hw := (D.analytic_z _ ((D.mem_pair _).mp hw.1).2).comp (analytic_finish w)

theorem Transfer.arg_eq (R : D.Transfer Q) (S : Slots Q Z) (p : P) (e : Ends) :
    (R.graph S).arg p e = D.args R.coeff (p,e) := S.undo _

end Frame

end
end Hilbert16.Interior
