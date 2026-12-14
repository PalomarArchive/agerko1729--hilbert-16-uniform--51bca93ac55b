module

public import Hilbert16.Interior.Cone

@[expose] public section

/-!
# Independent real endpoint domain for logarithmic annuli I and J

The analytic kernel includes the bounded slope as an
ordinary independent coordinate. Subtraction of the
zero-fast-profile restriction makes the vanishing explicit.
State factors can be included in the analytic kernel.
-/

namespace Hilbert16.Interior.TwoClock

open Dulac Set Filter Function
open scoped Topology

noncomputable section

abbrev Ordinary (Q : Type) (m : ℕ) := Q × Amplitudes m
abbrev Input (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × Plane

variable {m n : ℕ} {Q : Type} (D : Cone m n)

def Cone.kernel : Residual (Input Q m n) (Ordinary Q m) n where
  ordinary x := (x.1.1.1,D.slow.val x.1.1.2 x.1.2.2 x.2.1)
  fast x := D.fast.val x.1.2.1 x.1.2.2 x.2.1
  factor x := x.1.2.2.1
  damping _ := 0

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}
  {K : Set Q} {d ρ R : ℝ}

abbrev working (K : Set Q) (d : ℝ) : Set (Ordinary Q m) := K ×ˢ Metric.closedBall 0 d

variable (G : Envelope f (working K d) ρ R D.envelope)

structure At (w : Input Q m n) : Prop where
  cone : D.closed w.2.2
  inside : w.1.1 ∈ K
  slow : ‖w.1.2‖ ≤ d
  fast : ‖w.2.1‖ ≤ G.cap

variable {D G} {w : Input Q m n}

theorem At.regular (h : At D G w) {u : Plane} (hu : u ∈ Strip R) :
    Residual.At G D.kernel w w.2.2.1 u := by
  have h₀ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.1) (w,u) := analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.1.2) (w,u) := analyticAt_snd.comp analyticAt_fst
  have hv := analyticAt_snd.comp h₁
  have ht : AnalyticAt ℝ (fun v : Input Q m n × Plane => v.2.1) (w,u) := analyticAt_fst.comp analyticAt_snd
  refine ⟨(analyticAt_fst.comp h₀).prod (D.slow.analytic_val (analyticAt_snd.comp h₀) hv ht),
    D.fast.analytic_val (analyticAt_fst.comp h₁) hv ht, analyticAt_fst.comp hv,analyticAt_const,
    ⟨h.inside,mem_closedBall_zero_iff.mpr ((D.slow.norm_bound hu.1 h.cone.2.2.2.1).trans h.slow)⟩,
    G.controls (fun i => D.fast.fast_bound hu.1 h.fast i (h.cone.2.2.2.2 i)),
    le_of_eq (abs_of_nonneg h.cone.1),le_rfl⟩

theorem At.solve [CompleteSpace Q] (h : At D G w) {v : ℝ} (hv : |v| ≤ G.cap) :
    (w,v) ∈ valid (D.kernel.field f) ∧
      (∀ t ∈ Time, |solution (D.kernel.field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint (D.kernel.field f)) (w,v) :=
  Residual.solve h.cone.1 hv (fun _ hu => h.regular hu)

variable (D) (O : Domain Q)

def product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Domain X) (B : Domain Y) : Domain (X × Y) :=
  both (A.pull Prod.fst (fun _ => analyticAt_fst)) (B.pull Prod.snd (fun _ => analyticAt_snd))

theorem mem_product {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Domain X) (B : Domain Y) (x : X × Y) :
    x ∈ (product A B).U ↔ x.1 ∈ A.U ∧ x.2 ∈ B.U := mem_both ..

def Cone.domain (d δ : ℝ) : Domain (Input Q m n × ℝ) :=
  product (product (product O (ampBox d)) (product (ampBox δ) D.region))
    (window Domain.whole id (fun _ => analyticAt_id) δ)

theorem Cone.mem_domain {δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (v : Input Q m n × ℝ) :
    v ∈ (D.domain O d δ).U ↔ v.1.1.1 ∈ O.U ∧ ‖v.1.1.2‖ < d ∧ ‖v.1.2.1‖ < δ ∧
      v.1.2.2 ∈ D.region.U ∧ |v.2| < δ := by
  simp only [domain,mem_product,mem_ampBox hd,mem_ampBox hδ,mem_window _ _ _ hδ.le,
    Domain.whole,mem_univ,true_and,id_eq,and_assoc]

theorem Cone.admits (G : Envelope f (working K d) ρ R D.envelope) (hO : O.U ⊆ K) (hd : 0 < d)
    {v : Input Q m n × ℝ} (hv : v ∈ (D.domain O d G.cap).U) : At D G v.1 ∧ |v.2| ≤ G.cap := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (D.mem_domain O hd G.pos v).mp hv
  exact ⟨⟨D.corner h₄,hO h₁,h₂.le,h₃.le⟩,h₅.le⟩

end
end Hilbert16.Interior.TwoClock
