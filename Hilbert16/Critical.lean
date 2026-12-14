module

public import Hilbert16.Datum
public import Hilbert16.Curve
public import Hilbert16.Sard

@[expose] public section

/-!
# Regular charts and the critical system of Theorem 3.6

The multiplier is a covector. The tilt is computed as
`λ ∘ DₓF - Dₓρ`. We keep the original equations, append the
critical equations, and record the squared Jacobian determinant
as a new margin. A single tilt works for countably many fibres.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (D : Datum P X Y)

def minor (j : Y →L[ℝ] X) (z : P × X) : ℝ :=
  determinant ((jac D.f z).comp j)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem analytic_minor (j : Y →L[ℝ] X) : AnalyticOnNhd ℝ (D.minor j) D.dom.U :=
  fun z hz => (analytic_determinant _).comp
    (analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y)
      (analytic_jac (D.analytic z hz)) analyticAt_const)

def chart (j : Y →L[ℝ] X) : Datum P X Y where
  dom := D.dom.restrict (fun z => D.minor j z ^ 2)
    (fun z hz => (D.analytic_minor j z hz).fun_pow 2)
  f := D.f
  analytic z hz := D.analytic z hz.1

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem mem_chart (j : Y →L[ℝ] X) (p : P) (x : X) :
    x ∈ (D.chart j).fibre p ↔ x ∈ D.fibre p ∧ Bijective ((jac D.f (p,x)).comp j) := by
  change (((p,x) ∈ D.dom.U ∧ 0 < D.minor j (p,x) ^ 2) ∧ D.f (p,x) = 0) ↔ _
  rw [sq_pos_iff, minor, determinant_ne_zero]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem chart_fullRank (j : Y →L[ℝ] X) : (D.chart j).FullRank := by
  intro p x hx y
  obtain ⟨v, hv⟩ := ((D.mem_chart j p x).mp hx).2.2 y
  exact ⟨j v, hv⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem chart_regularSquare (j : Y ≃L[ℝ] X) : (D.chart j.toContinuousLinearMap).RegularSquare := by
  intro p x hx
  refine ⟨?_, D.chart_fullRank _ p x hx⟩
  intro u v huv
  obtain ⟨w, rfl⟩ := j.surjective u
  obtain ⟨z, rfl⟩ := j.surjective v
  exact congrArg j (((D.mem_chart _ _ _).mp hx).2.1 huv)

def multiplierProjection (z : P × (X × StrongDual ℝ Y)) : P × X := (z.1, z.2.1)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_multiplierProjection (z : P × (X × StrongDual ℝ Y)) :
    AnalyticAt ℝ multiplierProjection z :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)

def tiltMap (z : P × (X × StrongDual ℝ Y)) : StrongDual ℝ X :=
  z.2.2.comp (jac D.f (multiplierProjection z)) - jac D.rho (multiplierProjection z)

omit [FiniteDimensional ℝ P] in
theorem analytic_tiltMap (z : P × (X × StrongDual ℝ Y)) (hz : multiplierProjection z ∈ D.dom.U) :
    AnalyticAt ℝ D.tiltMap z := by
  have h := analytic_multiplierProjection z
  exact (analytic_bilin (ContinuousLinearMap.compL ℝ X Y ℝ)
    (analyticAt_snd.comp analyticAt_snd) ((analytic_jac (D.analytic _ hz)).comp h)).sub
    ((analytic_jac (D.analytic_rho _ hz)).comp h)

def lagrange (t : StrongDual ℝ X) : Datum P (X × StrongDual ℝ Y) (Y × StrongDual ℝ X) where
  dom := D.dom.pull multiplierProjection analytic_multiplierProjection
  f z := (D.f (multiplierProjection z), D.tiltMap z - t)
  analytic z hz := ((D.analytic _ hz).comp (analytic_multiplierProjection z)).prod
    ((D.analytic_tiltMap z hz).sub analyticAt_const)

def swapDual : (Y × StrongDual ℝ X) ≃L[ℝ] (X × StrongDual ℝ Y) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_strongDual, finrank_strongDual, add_comm])

def critical (t : StrongDual ℝ X) : Datum P (X × StrongDual ℝ Y) (Y × StrongDual ℝ X) :=
  (D.lagrange t).chart swapDual.toContinuousLinearMap

omit [FiniteDimensional ℝ P] in
theorem critical_regularSquare (t : StrongDual ℝ X) : (D.critical t).RegularSquare :=
  (D.lagrange t).chart_regularSquare swapDual

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem rank_slice (hr : D.FullRank) (p : P) (x : X) (hx : x ∈ D.fibre p) :
    Surjective (fderiv ℝ (D.eqn p) x) := by
  unfold eqn
  rw [← jac_eq (D.analytic _ hx.1)]
  exact hr p x hx

omit [FiniteDimensional ℝ P] in
theorem exists_regular_tilt (hr : D.FullRank) (p : ℕ → P) :
    ∃ t : StrongDual ℝ X, ∀ n, (D.lagrange t).fibre (p n) ⊆ (D.critical t).fibre (p n) := by
  obtain ⟨t, ht⟩ := exists_regular_dual_tilt (fun n => D.eqn (p n))
    (fun n z => D.tiltMap (p n,z)) (fun n => (D.slice (p n)).U)
    (fun n x hx => (D.analytic_eqn (p n) x hx).contDiffAt)
    (fun n x hx h0 => D.rank_slice hr (p n) x ⟨hx, h0⟩)
    (fun n z hz => ((D.analytic_tiltMap (p n,z) hz).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt)
  refine ⟨t, fun n z hz => ((D.lagrange t).mem_chart _ _ _).mpr ⟨hz, ?_⟩⟩
  rw [jac_eq ((D.lagrange t).analytic _ hz.1)]
  have h₀ : D.f (p n,z.1) = 0 := congrArg Prod.fst hz.2
  have h₁ : D.tiltMap (p n,z) - t = 0 := congrArg Prod.snd hz.2
  exact (ht n z hz.1 h₀ (sub_eq_zero.mp h₁)).comp swapDual.bijective

omit [FiniteDimensional ℝ P] in
theorem component_has_multiplier (hr : D.FullRank) (t : StrongDual ℝ X) (p : P)
    (a : D.fibre p) : ∃ z ∈ connectedComponent a, ∃ l, (z.val,l) ∈ (D.lagrange t).fibre p := by
  have : LocallyConnectedSpace ↥{x : X | x ∈ (D.slice p).U ∧ D.eqn p x = 0} :=
    regular_locallyConnectedSpace (D.slice p).isOpen
      (fun x hx => (D.analytic_eqn p x hx).contDiffAt) (D.rank_slice hr p)
  obtain ⟨z, hz, hm⟩ := D.component_minimum p t a
  have hu := z.property.1
  obtain ⟨l, hl⟩ := exists_multiplier_at_component_min (U := (D.slice p).U)
    (F := D.eqn p) z (D.slice p).isOpen (D.analytic_eqn p _ hu).contDiffAt
    (D.rank_slice hr _ _ z.property) ((D.slice p).analytic_tilted t _ hu).contDiffAt hm
  refine ⟨z, hz, l, hu, Prod.ext z.property.2 ?_⟩
  change (l.comp (jac D.f (p,z.val)) - jac D.rho (p,z.val)) - t = 0
  rw [jac_eq (D.analytic _ hu), jac_eq (D.analytic_rho _ hu)]
  change (l.comp (fderiv ℝ (D.eqn p) z.val) - fderiv ℝ (D.slice p).barrier z.val) - t = 0
  have hd := (((D.slice p).analytic_barrier _ hu).differentiableAt.hasFDerivAt.add
    t.hasFDerivAt).fderiv
  change fderiv ℝ ((D.slice p).tilted t) z.val = _ at hd
  rw [hl, hd, add_sub_cancel_left, sub_self]

omit [FiniteDimensional ℝ P] in
/-- Equations (3.5)–(3.6) count components, with a common tilt. -/
theorem count_components_by_critical (hr : D.FullRank) (p : ℕ → P) :
    ∃ t, ∀ n, ENat.card (ConnectedComponents (D.fibre (p n))) ≤
      ((D.critical t).fibre (p n)).encard := by
  obtain ⟨t, ht⟩ := D.exists_regular_tilt hr p
  refine ⟨t, fun n => ?_⟩
  let π : (D.critical t).fibre (p n) → ConnectedComponents (D.fibre (p n)) :=
    fun w => ConnectedComponents.mk
      ⟨w.val.1, w.property.1.1, congrArg Prod.fst w.property.2⟩
  have hπ : Surjective π := by
    intro c
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, hz, l, hl⟩ := D.component_has_multiplier hr t (p n) a
    exact ⟨⟨(z.val,l), ht n hl⟩, ConnectedComponents.coe_eq_coe'.mpr hz⟩
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  exact ENat.card_le_card_of_injective hσ.injective

end Hilbert16.Datum
