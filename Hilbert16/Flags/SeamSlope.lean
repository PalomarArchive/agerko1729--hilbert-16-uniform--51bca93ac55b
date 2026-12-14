module

public import Hilbert16.Flags.SeamExtend
public import Hilbert16.Flags.BandComposition

@[expose] public section

/-! At the top scale, ordinary derivatives of the constrained
fields are true complex derivatives on the horizontal chart. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

open scoped Classical
variable {H : Point n (ι→ℂ)→ℂ} {s b : ι→ℂ}
local notation "J" => Layout.jointPoint L bg a
local notation "F" => field L bg g D

def diff (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (a : α) (w : E) (H : Point n Y→ℂ) : Y →L[ℂ] ℂ :=
  (fderiv ℂ (H ∘ L.jointPoint bg a) w).comp (.inr ℂ _ _)

lemma joint_sense (h : DifferentiableAt ℂ (H ∘ J) w) (s : Y) :
    Response.sense L bg (0,s) H (J w) = diff L bg a w H s := by
  have ht (t : ℝ) : L.rebuild bg (J w + t • (0,s)) = J (w+t • (0,s)) := by
    obtain ⟨z,y⟩ := w
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
    change L.rebuild bg ((J (z,y)).1+0,y+t • s) = _
    rw [add_zero,L.joint_rebuild]
  simp only [Response.sense,ht]
  have hn : HasDerivAt (fun t : ℝ => w+t • (0,s)) (0,s) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℂ),s)).const_add w
  exact ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hn (by simp)).deriv

def column (T : GraphTangent n ι) (x : Point n Y) (j : ι) := T.row n j x

lemma tangent_sense (h : DifferentiableAt ℂ (H ∘ J) w) (T : GraphTangent n ι) :
    T.sense L bg (n+1) H (J w) = diff L bg a w H (column T (J w)) := by
  rw [CauchyGreen.eval_complex]
  simp only [GraphTangent.sense,Finset.sum_apply,Pi.mul_apply,joint_sense h,column,mul_comm]

lemma tangent_pivot (h : DifferentiableAt ℂ (D.root ∘ J) w) (T : GraphTangent n ι) :
    T.partialRow L bg D (n+1) (J w) = diff L bg a w D.root (column T (J w)) := by
  rw [GraphTangent.partialRow,Tree.centralBranch_self,tangent_sense h]

lemma analytic_diff (h : AnalyticAt ℂ (H ∘ J) w) (s : Y) :
    AnalyticAt ℂ (Response.sense L bg (0,s) H ∘ J) w := by
  have he : Response.sense L bg (0,s) H ∘ J =ᶠ[𝓝 w] fun u => fderiv ℂ (H ∘ J) u (0,s) :=
    h.eventually_analyticAt.mono fun _ hu => joint_sense hu.differentiableAt s
  exact (((h.fderiv.contDiffAt (n:=⊤)).clm_apply contDiffAt_const).analyticAt).congr he.symm

def Healthy (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (a : α) (w : E) : Profile n ι→Prop
  | .empty => True
  | .step P v D => Healthy L bg a w P ∧ AnalyticAt ℂ (D.root ∘ L.jointPoint bg a) w ∧
      (P.motion L bg v).partialRow L bg D (n+1) (L.jointPoint bg a w) ≠ 0

def tangentMap (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (a : α) (w : E) : Profile n ι→Y →ₗ[ℂ] Y
  | .empty => LinearMap.id
  | .step P v D =>
    let A := tangentMap L bg a w P
    let B := (diff L bg a w D.root).toLinearMap.comp A
    A - B.smulRight ((B v)⁻¹ • A v)

lemma Healthy.column (h : Healthy L bg a w P) (s : Y) :
    tangentMap L bg a w P s=RealProfile.column (P.motion L bg s) (J w) := by
  induction P generalizing s with
  | empty => rfl
  | step P v D ih =>
    obtain ⟨hp,ha,hu⟩ := h
    let A := tangentMap L bg a w P
    let B := diff L bg a w D.root
    change A s-B (A s) • ((B (A v))⁻¹ • A v)=_
    dsimp only [A,B]
    rw [ih hp,ih hp,←tangent_pivot ha.differentiableAt,←tangent_pivot ha.differentiableAt,←mul_smul]
    rfl

end Hilbert16.Flags.RealProfile



