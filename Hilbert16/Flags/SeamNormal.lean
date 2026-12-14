module

public import Hilbert16.Flags.SeamSlope

@[expose] public section

/-! Velocities of an analytic horizontal graph are exactly
the projections defined by its triangular constraints. -/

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

local notation "w'" => (Prod.fst w,g a w)
local notation "A" => (fderiv ℂ (g a) w)

def Normal (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (a : α) (w : E) (s : Y) : Profile n ι→Prop
  | .empty => True
  | .step P _ D => Normal L bg a w s P ∧ diff L bg a w D.root s=0

lemma Healthy.project (h : Healthy L bg a w P) (hn : Normal L bg a w b P) (hb : b-s ∈ P.offsets) :
    b = tangentMap L bg a w P s := by
  induction P generalizing s with
  | empty => exact sub_eq_zero.mp hb
  | step P v D ih =>
    obtain ⟨hp,ha,hc⟩ := h
    obtain ⟨hr,hz⟩ := hn
    obtain ⟨t,ht⟩ := hb
    have hu := ih hp hr (s:=s+t • v) (by rwa [sub_add_eq_sub_sub])
    rw [map_add,map_smul] at hu
    let T := tangentMap L bg a w P
    let K := diff L bg a w D.root
    have hd : K (T v) ≠ 0 := by
      simp only [T,K,hp.column,←tangent_pivot ha.differentiableAt]
      exact hc
    have he : K (T s)+t*K (T v)=0 := by
      rw [hu,map_add,map_smul] at hz;exact hz
    have he' : t= -(K (T s)*(K (T v))⁻¹) := by
      rw [←neg_mul,←div_eq_mul_inv,eq_div_iff hd]
      exact eq_neg_of_add_eq_zero_right he
    change b = T s - K (T s) • ((K (T v))⁻¹ • T v)
    rw [hu,he',neg_smul,mul_smul,sub_eq_add_neg]

lemma read_chain (hg : AnalyticAt ℂ (g a) w) (h : AnalyticAt ℂ (H ∘ J) w') (s : Y) :
    fderiv ℂ (H ∘ onState L bg g a) w (0,s) = diff L bg a w' H (A (0,s)) := by
  have hv := (hasFDerivAt_fst (𝕜:=ℂ) (p:=w)).prodMk hg.differentiableAt.hasFDerivAt
  have hs := (h.differentiableAt.hasFDerivAt.comp w hv).fderiv
  exact congrArg (fun k : E →L[ℂ] ℂ => k (0,s)) hs

lemma Healthy.normal (h : Healthy L bg a w' P) (hg : AnalyticAt ℂ (g a) w)
    (hz : ∀ᶠ x in 𝓝 w,P.solves (n+1) (onState L bg g a x)) (s : Y) : Normal L bg a w' (A (0,s)) P := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1 (hz.mono fun _ he => he.1),?_⟩
    have he : D.root ∘ onState L bg g a =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hz] with x hx
      simpa only [Tree.centralBranch_self,comp_apply] using hx.2
    rw [←read_chain hg h.2.1,he.fderiv_eq,fderiv_const_apply,zero_apply]

lemma Chart.velocity (h : Chart L bg P g a w) (hv : Healthy L bg a w' P) (s : Y) :
    A (0,s) = column (P.motion L bg s) (J w') := by
  rw [←hv.column]
  refine hv.project (hv.normal h.analytic (h.near.mono fun _ hu => hu.2) s) ?_
  let γ := fun t:ℝ => w+t • (0,s)
  have ht : HasDerivAt γ (0,s) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℂ),s)).const_add w
  have he : w=γ 0 := by simp [γ]
  have hd := (h.analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht he
  have hh := (hasFDerivAt_snd (𝕜:=ℝ) (p:=γ 0)).comp_hasDerivAt 0 ht
  have hr := ht.continuousAt.tendsto
  rw [←he] at hr
  exact Profile.deriv_offset (hd.sub hh) ((hr.eventually h.near).mono fun _ hx => hx.1)

theorem Chart.partialSlot (h : Chart L bg P g a w) (hv : Healthy L bg a w' P)
    (hh : AnalyticAt ℂ (H ∘ J) w') (v : ι→ℝ) :
    RealProfile.partialSlot v (H ∘ onState L bg g a) w =
      (P.motion L bg (lift v)).sense L bg (n+1) H (J w') := by
  rw [RealProfile.partialSlot,direction,read_chain h.analytic hh,h.velocity hv,tangent_sense hh.differentiableAt]

end Hilbert16.Flags.RealProfile

