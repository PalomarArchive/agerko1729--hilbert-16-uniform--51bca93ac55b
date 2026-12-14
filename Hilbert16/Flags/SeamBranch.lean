module

public import Hilbert16.Flags.SeamBase

@[expose] public section

/-! A regular transverse pivot extends the real profile and
gives a single analytic germ at each late real point. -/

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


variable {F G : α → ℂ × (ι→ℂ) → ℂ} {c : ℝ}

structure Pivot (e : Filter (α × ℝ)) (y v : ι→ℝ) (F : α → E → ℂ) (c : ℝ) : Prop where
  regular : RealField e y F
  value : Tendsto (readField F) (e ×ˢ 𝓝 y) (𝓝 0)
  speed : Tendsto (readField fun a => partialSlot v (F a)) (e ×ˢ 𝓝 y) (𝓝 (c:ℂ))
  unit : c ≠ 0

def scalar (v : ι→ℝ) (F : α → E → ℂ) (x : Z) := real v F x.1.1 (parameter x)
def next (v : ι→ℝ) (F : α → E → ℂ) (a : α) (x : E) := displace v (x,root v F a x)
def forward (v : ι→ℝ) (F : α → E → ℂ) (x : Z) := offset v (x,scalar v F x)
def inheritField (v : ι→ℝ) (F G : α → E → ℂ) (a : α) := G a ∘ next v F a

local notation "s" => scalar v F
local notation "h₀" => root v F
variable (h : Pivot e y v F c)
include h

private theorem pivot_moves :
    let H := fun x : Z => jointTrial v (F x.1.1)
    (∀ᶠ z in (Ω) ×ˢ 𝓝 (0:ℝ),RealAlong (H z.1) enter (parameter z.1) z.2) ∧
    Tendsto (fun z : Z × ℝ => verticalD (H z.1) (enter (parameter z.1),z.2)) ((Ω) ×ˢ 𝓝 (0:ℝ)) (𝓝 (c:ℂ)) ∧
    Tendsto (fun x => H x (enter (parameter x),((0:ℝ):ℂ))) Ω (𝓝 0) := by
  let H := fun x : Z => jointTrial v (F x.1.1)
  have hd := (offset_continuous (e:=e) (y:=y) (v:=v)).eventually h.regular
  have ha : ∀ᶠ z in (Ω) ×ˢ 𝓝 (0:ℝ),RealAlong (H z.1) enter (parameter z.1) z.2 := by
    filter_upwards [hd] with z hz
    rw [offset_parameter] at hz
    exact hz.along
  have hb : Tendsto (fun z : Z × ℝ => verticalD (H z.1) (enter (parameter z.1),z.2)) ((Ω) ×ˢ 𝓝 (0:ℝ)) (𝓝 (c:ℂ)) := by
    refine (h.speed.comp (offset_continuous (v:=v))).congr' ?_
    filter_upwards [hd] with z hz
    have ht := hz.1
    rw [offset_parameter,enter_move] at ht
    simp only [comp_apply,readField,offset_parameter,enter_move,H]
    exact (vertical_trial ht).symm
  have hc : Tendsto (fun x => H x (enter (parameter x),((0:ℝ):ℂ))) Ω (𝓝 0) := by
    simp only [H,jointTrial,comp_apply,ofReal_zero,displace,zero_smul,add_zero]
    exact h.value
  exact ⟨ha,hb,hc⟩
attribute [local irreducible] verticalD complexRoot realRoot jointTrial
theorem Pivot.branch : Tendsto s Ω (𝓝 0) ∧
    (∀ᶠ x in Ω,Branch (jointTrial v (F x.1.1)) (enter (parameter x)) (s x) (h₀ x.1.1) ∧
       h₀ x.1.1 ∘ enter =ᶠ[𝓝 (parameter x)] ofReal ∘ real v F x.1.1) ∧
    ∀ᶠ z in (Ω) ×ˢ 𝓝 (0:ℝ),readField F (offset v z)=0 → z.2=s z.1  := by
  have ho := complex_branch (l:=Ω) («E»:=E) (X:=R) (c:=c) (a:=parameter) (f:=fun x : Z => jointTrial v (F x.1.1))
    (b:=0) enter leave leave_enter h.unit (pivot_moves h).1 (pivot_moves h).2.1 (pivot_moves h).2.2
  refine ⟨ho.1,ho.2.1,?_⟩
  filter_upwards [ho.2.2] with z hz he
  rw [readField,offset_parameter,enter_move] at he
  apply hz
  unfold jointTrial
  exact he

lemma Pivot.forward : Tendsto (forward v F) Ω Ω :=
  (offset_continuous (v:=v)).comp (tendsto_id.prodMk h.branch.1)

lemma Pivot.fixed : ∀ᶠ x in Ω, next v F x.1.1 (enter (parameter x)) = enter (parameter (RealProfile.forward v F x)) := by
  filter_upwards [h.branch.2.1] with x hx
  rw [RealProfile.forward,offset_parameter,enter_move,next,hx.1.value]

lemma Pivot.realField : RealField e y (root v F) :=
  h.branch.2.1.mono fun _ hx => ⟨hx.1.analytic,hx.2.mono fun _ he => congrArg im he⟩

lemma Pivot.inherit (hg : RealField e y G) : RealField e y (inheritField v F G) := by
  filter_upwards [h.branch.2.1,h.forward.eventually hg,h.fixed] with x hx hg he
  let H := next v F x.1.1
  let w := parameter x
  have hf : AnalyticAt ℂ H (enter w) := (move_analytic _).comp (analyticAt_id.prod hx.1.analytic)
  refine ⟨hg.1.comp_of_eq hf he,?_⟩
  have ht : Tendsto (leave ∘ H ∘ enter) (𝓝 w) (𝓝 (parameter (RealProfile.forward v F x))) := by
    have hh := leave.continuous.continuousAt.comp (hf.continuousAt.comp enter.continuous.continuousAt)
    change ContinuousAt (leave ∘ H ∘ enter) w at hh
    simpa only [comp_apply,H,w,he,leave_enter] using hh.tendsto
  filter_upwards [ht.eventually hg.2,hx.2] with t ht he
  change (G x.1.1 (enter (leave (H (enter t))))).im=0 at ht
  change (G x.1.1 (H (enter t))).im=0
  have ha : H (enter t) = enter (realMove v (t,real v F x.1.1 t)) := by
    rw [enter_move];exact congrArg (fun z => displace v (enter t,z)) he
  rwa [ha,leave_enter,←ha] at ht

end Hilbert16.Flags.RealProfile









