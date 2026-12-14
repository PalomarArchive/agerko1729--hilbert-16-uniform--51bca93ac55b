module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Admissible domains and proper barriers (§3.1)

Positive-margin completeness is expressed by closedness in the *ambient*
space of every positive-margin superlevel set. On a finite-dimensional
space with continuous margins this is equivalent to the sequential
condition of Definition 3.1. Pullback covers both adjoining coordinates
and fixing coordinates. A new inequality is imposed on the previous
domain, so denominators can be inverted after their squares are recorded.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Hilbert16

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  isOpen : IsOpen U
  size : ℕ
  g : Fin size → E → ℝ
  positive : ∀ i x, x ∈ U → 0 < g i x
  analytic : ∀ i, AnalyticOnNhd ℝ (g i) U
  complete : ∀ δ : ℝ, 0 < δ → IsClosed {x | x ∈ U ∧ ∀ i, δ ≤ g i x}

namespace Domain

variable (D : Domain E)

def pull (f : F → E) (hf : ∀ x, AnalyticAt ℝ f x) : Domain F where
  U := f ⁻¹' D.U
  isOpen := D.isOpen.preimage (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  size := D.size
  g i x := D.g i (f x)
  positive i x hx := D.positive i (f x) hx
  analytic i x hx := (D.analytic i _ hx).comp (hf x)
  complete δ hδ := (D.complete δ hδ).preimage
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)

def restrict (h : E → ℝ) (hh : AnalyticOnNhd ℝ h D.U) : Domain E where
  U := D.U ∩ h ⁻¹' Ioi 0
  isOpen := hh.continuousOn.isOpen_inter_preimage D.isOpen isOpen_Ioi
  size := D.size + 1
  g := Fin.cons h D.g
  positive i := Fin.cases (fun _ hx => hx.2) (fun j x hx => D.positive j x hx.1) i
  analytic i := Fin.cases (fun x hx => hh x hx.1) (fun j x hx => D.analytic j x hx.1) i
  complete δ hδ := by
    let K := {x | x ∈ D.U ∧ ∀ i, δ ≤ D.g i x}
    have hc := (hh.continuousOn.mono (show K ⊆ D.U from fun _ hx => hx.1)
      ).preimage_isClosed_of_isClosed (D.complete δ hδ) (isClosed_Ici (a := δ))
    convert hc using 1
    ext x
    simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · exact fun ⟨⟨hu, _⟩, h₀, hg⟩ => ⟨⟨hu, hg⟩, h₀⟩
    · exact fun ⟨⟨hu, hg⟩, h₀⟩ => ⟨⟨hu, hδ.trans_le h₀⟩, h₀, hg⟩

variable [FiniteDimensional ℝ E]

/-- Use a positive definite quadratic form even on products with the max norm. -/
def coords (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

def quad (x : E) : ℝ := ‖coords E x‖ ^ 2

theorem analytic_quad (x : E) : AnalyticAt ℝ quad x := by
  let e := (coords E).toContinuousLinearMap
  let B := innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have H := (B.analyticAt_bilinear (e x, e x)).comp₂ (e.analyticAt x) (e.analyticAt x)
  change AnalyticAt ℝ (fun y => inner ℝ (coords E y) (coords E y)) x at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

def barrier (x : E) : ℝ := 1 + quad x + ∑ i, (D.g i x)⁻¹ ^ 2

theorem analytic_barrier : AnalyticOnNhd ℝ D.barrier D.U := by
  intro x hx
  exact (analyticAt_const.add (analytic_quad x)).add
    (Finset.univ.analyticAt_fun_sum fun i _ =>
      ((D.analytic i x hx).inv (D.positive i x hx).ne').fun_pow 2)

def tilted (ℓ : StrongDual ℝ E) (x : E) : ℝ := D.barrier x + ℓ x

theorem analytic_tilted (ℓ : StrongDual ℝ E) : AnalyticOnNhd ℝ (D.tilted ℓ) D.U :=
  fun x hx => (D.analytic_barrier x hx).add (ℓ.analyticAt x)

def tiltNorm (ℓ : StrongDual ℝ E) : ℝ := ‖ℓ.comp (coords E).symm.toContinuousLinearMap‖

theorem tilt_estimate (ℓ : StrongDual ℝ E) (x : E) :
    quad x / 2 + ∑ i, (D.g i x)⁻¹ ^ 2 ≤ D.tilted ℓ x + tiltNorm ℓ ^ 2 / 2 := by
  have h : ‖ℓ x‖ ≤ tiltNorm ℓ * ‖coords E x‖ := by
    simpa [tiltNorm] using (ℓ.comp (coords E).symm.toContinuousLinearMap).le_opNorm (coords E x)
  rw [Real.norm_eq_abs] at h
  have hl := (abs_le.mp h).1
  unfold tilted barrier quad
  nlinarith only [hl, sq_nonneg (tiltNorm ℓ - ‖coords E x‖)]

theorem tilted_bddBelow (ℓ : StrongDual ℝ E) : BddBelow (range (D.tilted ℓ)) := by
  refine ⟨-(tiltNorm ℓ ^ 2 / 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hs : 0 ≤ ∑ i, (D.g i x)⁻¹ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ quad x := sq_nonneg _
  linarith only [D.tilt_estimate ℓ x, hs, hq]

theorem compact_sublevel (ℓ : StrongDual ℝ E) (c : ℝ) :
    IsCompact {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} := by
  let R := |c| + tiltNorm ℓ ^ 2 + 2
  have hR : 0 < R := by unfold R; positivity
  have bound (x : E) (hx : x ∈ D.U) (hc : D.tilted ℓ x ≤ c) :
      ‖coords E x‖ ≤ R ∧ ∀ i, R⁻¹ ≤ D.g i x := by
    have ht := D.tilt_estimate ℓ x
    have hs : 0 ≤ ∑ i, (D.g i x)⁻¹ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold quad at ht
    constructor
    · unfold R
      nlinarith only [ht, hs, hc, le_abs_self c, sq_nonneg (‖coords E x‖ - 1),
        sq_nonneg (tiltNorm ℓ)]
    · intro i
      apply (inv_le_comm₀ hR (D.positive i x hx)).mpr
      have hi : (D.g i x)⁻¹ ^ 2 ≤ ∑ j, (D.g j x)⁻¹ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (D.g j x)⁻¹) (Finset.mem_univ i)
      unfold R
      nlinarith only [ht, hi, hc, le_abs_self c, sq_nonneg ((D.g i x)⁻¹ - 1/2),
        sq_nonneg ‖coords E x‖, sq_nonneg (tiltNorm ℓ)]
  let K := {x | x ∈ D.U ∧ ∀ i, R⁻¹ ≤ D.g i x}
  have hK : IsClosed K := D.complete _ (inv_pos.mpr hR)
  have hc : IsClosed {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} := by
    have he : {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} = K ∩ D.tilted ℓ ⁻¹' Iic c := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, (bound x hx.1 hx.2).2⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [he]
    exact ((D.analytic_tilted ℓ).continuousOn.mono (fun _ hx => hx.1)
      ).preimage_isClosed_of_isClosed hK isClosed_Iic
  refine ((coords E).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall 0 R)).of_isClosed_subset hc ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr (bound x hx.1 hx.2).1

end Domain
end Hilbert16
