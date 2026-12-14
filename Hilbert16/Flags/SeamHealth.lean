module

public import Hilbert16.Flags.SeamNormal

@[expose] public section

/-! Regularity of the equations implies regularity of all
columns of the constrained horizontal differential. -/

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

lemma analytic_sense (T : GraphTangent n ι) (hh : AnalyticAt ℂ (H ∘ J) w)
    (ht : ∀ i,AnalyticAt ℂ (T.row n i ∘ J) w) :
    AnalyticAt ℂ (T.sense L bg (n+1) H ∘ J) w := by
  simp only [GraphTangent.sense,comp_def,Finset.sum_apply,Pi.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => (ht i).mul (analytic_diff hh _)

lemma Healthy.analytic (h : Healthy L bg a w P) (s : Y) (i : ι) :
    AnalyticAt ℂ ((P.motion L bg s).row n i ∘ J) w := by
  induction P generalizing s i with
  | empty => exact analyticAt_const
  | step P v D ih =>
    obtain ⟨hp,hD,hn⟩ := h
    have hk (v : Y) : AnalyticAt ℂ ((P.motion L bg v).partialRow L bg D (n+1) ∘ J) w := by
      rw [GraphTangent.partialRow,Tree.centralBranch_self]
      exact analytic_sense _ hD (ih hp v)
    exact (ih hp s i).sub (((hk s).mul ((hk v).inv hn)).mul (ih hp v i))

lemma Healthy.sense (h : Healthy L bg a w P) (s : Y) (hh : AnalyticAt ℂ (H ∘ J) w) :
    AnalyticAt ℂ ((P.motion L bg s).sense L bg (n+1) H ∘ J) w :=
  analytic_sense _ hh (h.analytic s)

lemma Healthy.near (h : Healthy L bg a w P) : ∀ᶠ z in 𝓝 w,Healthy L bg a z P := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step P v D ih =>
    obtain ⟨hp,hD,hn⟩ := h
    have hh : AnalyticAt ℂ ((P.motion L bg v).partialRow L bg D (n+1) ∘ J) w := by
      rw [GraphTangent.partialRow,Tree.centralBranch_self]
      exact hp.sense v hD
    filter_upwards [ih hp,hD.eventually_analyticAt,hh.continuousAt.eventually_ne hn] with z hz ha he
    exact ⟨hz,ha,he⟩

lemma Chart.propagate (h : Chart L bg P g a w) : ∀ᶠ x in 𝓝 w,Chart L bg P g a x := by
  filter_upwards [h.analytic.eventually_analyticAt,(continuousAt_id.prodMk h.analytic.continuousAt).eventually h.graph.eventually_nhds]
    with x ha hg
  exact ⟨ha,hg⟩

def reads (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (H : Point n Y→ℂ) (a : α) :=
  H ∘ onState L bg g a

def repeated (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (s : Y)
    (H : Point n Y→ℂ) (j : ℕ) := ((P.motion L bg s).sense L bg (n+1))^[j] H

lemma Healthy.repeated (h : Healthy L bg a w P) (s : Y) (hh : AnalyticAt ℂ (H ∘ J) w) (j : ℕ) :
    AnalyticAt ℂ (RealProfile.repeated L bg P s H j ∘ J) w := by
  induction j with
  | zero => exact hh
  | succ j ih =>
    rw [RealProfile.repeated,iterate_succ_apply']
    exact h.sense s ih

lemma Chart.slots (h : Chart L bg P g a w) (hv : Healthy L bg a (w.1,g a w) P)
    (hh : AnalyticAt ℂ (H ∘ J) (w.1,g a w)) (v : ι→ℝ) (j : ℕ) :
    slot v (reads L bg g H) j a =ᶠ[𝓝 w] reads L bg g (repeated L bg P (lift v) H j) a := by
  induction j with
  | zero => exact .rfl
  | succ j ih =>
    have ht := (continuousAt_fst.prodMk h.analytic.continuousAt).tendsto
    filter_upwards [ih.eventually_nhds,h.propagate,ht.eventually hv.near,ht.eventually hh.eventually_analyticAt] with z he hc hp hq
    rw [slot,iterate_succ_apply',repeated,iterate_succ_apply']
    have hk := hc.partialSlot hp (hp.repeated (lift v) hq j) v
    exact (congrArg (fun b : E→L[ℂ] ℂ => b (direction v)) (Filter.EventuallyEq.fderiv_eq he)).trans hk

end Hilbert16.Flags.RealProfile


