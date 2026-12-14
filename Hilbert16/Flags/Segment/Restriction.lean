module

public import Hilbert16.Flags.Segment.Reach
public import Hilbert16.Flags.Segment.Orders
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-! Pull estimates from the complex trial to the real step. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

open QuotientEstimate
variable {v : ι → ℂ} {side : Bool} {a b : ℝ}
local notation "W" => P.lens bg v d
local notation "U" => (height i ∘ P.point)
local notation "V" => (height i ∘ point W)
local notation "ℬ" => P.border p i side
local notation "𝒲" => border W p i side

variable (P bg v)
def complexTrace (F : Point n (ι→ℂ) → ℂ) (x : β × ℂ) (t : ℂ) := F (L.trialPoint bg v (P.point x.1) t)
def realTrace (F : Point n (ι→ℂ) → ℂ) (x : β) (t : ℝ) := F (L.trialPoint bg v (P.point x) t)
variable {P bg v} {F : Point n (ι→ℂ) → ℂ} {s : ℕ}
variable (r : P.Reach bg v d p i side a)

include r in
theorem Reach.orders (he : Response.Orders 𝒲 V b s (P.clip v d) (P.complexTrace bg v F)) :
    Response.Orders (zone ℬ) (U ∘ Prod.fst) b s (span U a) (fun x => P.realTrace bg v F x.1) := by
  have h₁ : Response.Orders (zone ℬ) (U ∘ Prod.fst) b s (P.clip v d ∘ travel U a)
    (P.complexTrace bg v F ∘ travel U a) :=
    ⟨r.go.eventually he.smooth,fun k hk => r.rate (he.bound k hk)⟩
  have hu : Tendsto (U ∘ Prod.fst) (zone ℬ) atTop := r.high.comp tendsto_fst
  exact (h₁.move r.full).comp (x:=span U a) (f:=fun _ => Complex.ofReal) hu
    (Response.Orders.analytic hu (Complex.ofRealCLM.analyticAt _) r.step)

include r in
theorem Reach.stretch (he : Rate 𝒲 V b (F ∘ (W).point))
    (hw : (W).point =ᶠ[expanded m] fun w => L.trialPoint bg v (P.point w.1) (P.clip v d w)) :
    StripRate ℬ U b (stretch (P.realTrace bg v F) U a) := by
  refine (r.rate he).congr ?_
  filter_upwards [r.go.eventually (hw.filter_mono ((W).border_le ..)),r.full] with x hx he
  change F ((W).point (travel U a x)) = _
  rw [hx,he]; rfl

end Hilbert16.Flags.Layout.TargetFamily

namespace Hilbert16.Flags.Response.Orders
open Implicit QuotientEstimate TrialSegment
variable {β : Type} {m : Filter β} {U : β → ℝ} {a b : ℝ} {f : β → ℝ → ℂ}

theorem stretch_two (h : Orders (zone m) (U ∘ Prod.fst) b 2
    (Layout.TargetFamily.span U a) (fun x => f x.1)) :
    StripRate m U b (stretch (df (df f)) U a) := by
  refine (h.bound 2 le_rfl).of_le (.of_forall fun x => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
  exact le_rfl

theorem stretch_one (h : Orders (zone m) (U ∘ Prod.fst) b 2
    (Layout.TargetFamily.span U a) (fun x => f x.1)) :
    (∀ᶠ i in m,DifferentiableAt ℝ (f i) 0) ∧ Rate m U b (QuotientEstimate.first f) := by
  have ht : Tendsto (fun x => (x,(0:ℝ))) m (zone m) := tendsto_section ⟨le_rfl,zero_le_one⟩
  constructor
  · filter_upwards [ht.eventually h.smooth] with x hx
    simp only [Layout.TargetFamily.span,zero_mul] at hx
    exact hx.differentiableAt (by norm_num)
  intro c hc
  filter_upwards [ht.eventually (h.bound 1 (by decide) c hc)] with x hx
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Layout.TargetFamily.span,zero_mul,
    comp_apply,QuotientEstimate.first,df] using hx

end Hilbert16.Flags.Response.Orders
