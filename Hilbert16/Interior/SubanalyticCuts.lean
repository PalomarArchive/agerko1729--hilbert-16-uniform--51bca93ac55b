module

public import Hilbert16.Interior.GraphCuts
public import Hilbert16.Connectors.Frame

@[expose] public section

/-!
# Uniform stratification for presented arcs of polynomial vector fields

Only the graph of the cut, in its given parameter interval,
needs a finite compact analytic presentation. The field coefficients
may be completely arbitrary, since a common scalar normalization
does not change the singular or tangent tests (§12.34).
-/

noncomputable section
open Dulac Set
namespace Hilbert16.Geometry.CutGraph

open Projection Connector

variable {d : ℕ} {α : Type} {σ v : α → ℝ → Plane} {I : α → Set ℝ}

def graph (σ : ℝ → Plane) (I : Set ℝ) := (fun t => (t,σ t)) '' I

def lift (z : (ℝ × Plane) × Data d) : Point := (z.1.1,z.1.2,system z.2 z.1.2)

theorem analytic_lift (z : (ℝ × Plane) × Data d) : AnalyticAt ℝ lift z := by
  have h : AnalyticAt ℝ (fun w : (ℝ × Plane) × Data d => w.1.2) z :=
    analyticAt_snd.comp analyticAt_fst
  exact (analyticAt_fst.comp analyticAt_fst).prod (h.prod
    (((analytic_val _).comp ((analyticAt_fst.comp analyticAt_snd).prod h)).prod
    ((analytic_val _).comp ((analyticAt_snd.comp analyticAt_snd).prod h))))

theorem bounded (h : Presented (fun a => graph (σ a) (I a))) (p : α → Data d)
    {K : Set (Data d)} (hk : IsCompact K) (hp : ∀ a, p a ∈ K) :
    Presented (fun a => point (system (p a)) (σ a) '' I a) := by
  have he : (fun a => point (system (p a)) (σ a) '' I a) =
      fun a => lift '' (graph (σ a) (I a) ×ˢ {p a}) := by
    ext a z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨((t,σ a t),p a),⟨⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    rintro ⟨⟨_,_⟩,⟨⟨t,ht,rfl⟩,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩
  rw [he]
  exact (h.prod (.basic (Basic.parameter hk hp))).map _ analytic_lift

theorem system_scale (b : ℝ) (p : Data d) (z : Plane) :
    system (b • p) z = b • system p z :=
  Prod.ext (val_scale b p.1 z) (val_scale b p.2 z)

theorem det_scale (b : ℝ) (u w : Plane) : det (b • u) w = b * det u w := by
  change b*u.1*w.2 - b*u.2*w.1 = b*(u.1*w.2-u.2*w.1)
  ring

theorem rescaled {V W : α → Plane → Plane}
    (h : Presented (fun a => point (W a) (σ a) '' I a))
    (hr : ∀ a z, W a z = 0 ↔ V a z = 0)
    (hm : ∀ a z w, det (W a z) w = 0 ↔ det (V a z) w = 0)
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  have ht := secant_uniform (V := W) ho hd (secants h).uniform
  have hs := (singular h).uniform
  simp_rw [hr] at hs
  simp_rw [hm] at ht
  exact projected_cuts ho hi hd hc hs ht

theorem polynomial (h : Presented (fun a => graph (σ a) (I a)))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) (p : α → Data d) :
    ∃ n, ∀ a, Nonempty (Pieces (system (p a)) (σ a '' I a) (n+(n+1)) (n+1)) := by
  let b := fun a => (‖p a‖ + 1)⁻¹
  let q := fun a => b a • p a
  have hb (a) : 0 < b a := by unfold b; positivity
  have hn (a) : q a ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb a)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖p a‖+1)).mpr (by linarith)
  have hg := bounded h q (isCompact_closedBall _ _) hn
  have hr (a) (z) : system (q a) z = 0 ↔ system (p a) z = 0 := by
    simp only [q,system_scale,smul_eq_zero,(hb a).ne',false_or]
  have hm (a) (z w) : det (system (q a) z) w = 0 ↔ det (system (p a) z) w = 0 := by
    simp only [q,system_scale,det_scale,mul_eq_zero,(hb a).ne',false_or]
  exact rescaled (V := fun a => system (p a)) (W := fun a => system (q a)) hg hr hm ho hi hd hc

/-- The same bound works for every polynomial pair of the declared degree. -/
theorem polynomial_fields (h : Presented (fun a => graph (σ a) (I a)))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) (d : ℕ) :
    ∃ n, ∀ a (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      Nonempty (Pieces (field P Q) (σ a '' I a) (n+(n+1)) (n+1)) := by
  let W := α × Data d
  obtain ⟨n,hn⟩ := polynomial (h.reparam (fun a : W => a.1))
    (fun a => ho a.1) (fun a => hi a.1) (fun a => hd a.1) (fun a => hc a.1) Prod.snd
  refine ⟨n,fun a P Q hP hQ => ?_⟩
  obtain ⟨p,hp⟩ := polynomial_system hP hQ
  rw [← hp]
  exact hn (a,p)

end Hilbert16.Geometry.CutGraph
