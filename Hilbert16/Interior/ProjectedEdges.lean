module

public import Hilbert16.Interior.PlaneStrata

@[expose] public section

/-!
# Noninterior points in compactly presented planar families

Boundary arcs need not be supplied. The projection may have
singular or positive-dimensional fibres. The conclusion controls
the part of the boundary belonging to the set. For a finite
partition this suffices for the complement of all open interiors.
-/

noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry
open Projection

def rim {X : Type} [TopologicalSpace X] (s : Set X) := s \ interior s

theorem rim_union {X : Type} [TopologicalSpace X] (s t : Set X) : rim (s ∪ t) ⊆ rim s ∪ rim t := by
  rintro x ⟨h|h,he⟩
  · exact Or.inl ⟨h,fun h => he (interior_mono subset_union_left h)⟩
  exact Or.inr ⟨h,fun h => he (interior_mono subset_union_right h)⟩

variable {α : Type} {V : α → Plane → Plane} {T : α → Set (Plane × Plane)}

theorem projected_edges (h : Presented T) (hv : ∀ a x, x ∈ T a → agrees x.2 (V a x.1)) :
    ∃ n, ∀ a, Classed (V a) (rim (Prod.fst '' T a)) n := by
  induction h with
  | empty =>
    refine ⟨0,fun _ => ?_⟩
    simpa [rim] using Classed.empty
  | basic h =>
    obtain ⟨D,p,f,K,h⟩ := h
    let u := Prod.fst ∘ f
    let w := Prod.snd ∘ f
    have hu : CompactData D u K :=
      ⟨h.compact,h.inside,h.eqn,h.margins,fun z hz => analyticAt_fst.comp (h.analytic z hz)⟩
    have he : EdgeData D u w K p V :=
      ⟨hu,fun z hz => analyticAt_snd.comp (h.analytic z hz),fun a x hx => hv a _ ⟨x,hx,rfl⟩⟩
    obtain ⟨n,hn⟩ := he.stratification
    refine ⟨n,fun a => ?_⟩
    rw [show Prod.fst '' output D p f a = output D p u a from image_image ..]
    exact hn a
  | union _ _ ih ih' =>
    obtain ⟨n,hn⟩ := ih (fun a x hx => hv a x (Or.inl hx))
    obtain ⟨m,hm⟩ := ih' (fun a x hx => hv a x (Or.inr hx))
    refine ⟨n+m,fun a => ?_⟩
    rw [image_union]
    exact ((hn a).union (hm a)).mono (rim_union ..)

namespace Edges
open Connector

variable {d : ℕ} {s : α → Set Plane}

def lift (z : Plane × Data d) : Plane × Plane := (z.1,system z.2 z.1)

theorem analytic_lift (z : Plane × Data d) : AnalyticAt ℝ lift z :=
  analyticAt_fst.prod
    (((analytic_val _).comp ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst)).prod
    ((analytic_val _).comp ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_fst)))

theorem polynomial (hs : Presented s) (p : α → Data d) :
    ∃ n, ∀ a, Classed (system (p a)) (rim (s a)) n := by
  let b := fun a => (‖p a‖+1)⁻¹
  let q := fun a => b a • p a
  have hb (a) : 0 < b a := by unfold b; positivity
  have hn (a) : q a ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb a)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖p a‖+1)).mpr (by linarith)
  have hq := Basic.parameter (isCompact_closedBall _ _) hn
  let T := fun a => lift '' (s a ×ˢ {q a})
  have ht : Presented T := (hs.prod (.basic hq)).map _ analytic_lift
  have hv (a) : ∀ x ∈ T a, agrees x.2 (system (p a) x.1) := by
    rintro _ ⟨⟨z,r⟩,⟨_,rfl⟩,rfl⟩
    exact ⟨b a,(hb a).ne',CutGraph.system_scale _ _ _⟩
  have he (a) : Prod.fst '' T a = s a := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy.1
    intro hz
    exact ⟨_,⟨(z,q a),⟨hz,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨n,hn⟩ := projected_edges (V := fun a => system (p a)) ht hv
  exact ⟨n,fun a => by rw [← he a]; exact hn a⟩

theorem polynomial_fields (hs : Presented s) (d : ℕ) :
    ∃ n, ∀ a (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      Nonempty (Pieces (field P Q) (rim (s a)) n n) := by
  obtain ⟨n,hn⟩ := polynomial (hs.reparam (fun a : α × Data d => a.1)) Prod.snd
  refine ⟨n,fun a P Q hP hQ => ?_⟩
  obtain ⟨p,hp⟩ := polynomial_system hP hQ
  rw [← hp]
  exact (hn (a,p)).pieces

end Edges
end Hilbert16.Geometry
