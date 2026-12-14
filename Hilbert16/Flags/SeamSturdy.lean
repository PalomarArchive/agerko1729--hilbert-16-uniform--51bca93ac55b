module

public import Hilbert16.Flags.SeamHealth
public import Hilbert16.Flags.SeamReplay
public import Hilbert16.Flags.SeamVisit

@[expose] public section

/-! The nonzero vertical slope of a new pivot makes all
subsequent directional tests on the section analytic. -/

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
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {H : Point n (ι→ℂ)→ℂ}

def output (g : α→E→Y) (x : Z) := ((x.1.2:ℂ),g x.1.1 (enter (parameter x)))
def Sound (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (g : α→E→Y) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Healthy L bg x.1.1 (output g x) P

def Hol (e : Filter (α × ℝ)) (y : ι→ℝ) (L : Layout f l n)
    (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (H : Point n Y→ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,AnalyticAt ℂ (H ∘ L.jointPoint bg x.1.1) (output g x)

lemma Charts.analytic (h : Charts e y L bg P g) (hh : Hol e y L bg g H) :
    ∀ᶠ x in Ω,AnalyticAt ℂ (reads L bg g H x.1.1) (enter (parameter x)) := by
  filter_upwards [h,hh] with x hg ha
  exact ha.comp_of_eq (analyticAt_fst.prod hg.analytic) rfl

lemma Sound.agree (h : Sound e y L bg P g) (hg : Charts e y L bg P g) (hh : Hol e y L bg g H)
    (v : ι→ℝ) (j : ℕ) :
    Agreement e y (reads L bg g (repeated L bg P (lift v) H j)) (slot v (reads L bg g H) j) := by
  filter_upwards [h,hg,hh] with x hp hg hh
  exact (hg.slots hp hh v j).symm

lemma Pivot.output (h : Pivot e y v F c) : ∀ᶠ x in Ω,RealProfile.output g₁ x =
    RealProfile.output g (RealProfile.forward v F x) := by
  filter_upwards [h.fixed] with x hx
  exact Prod.ext rfl (congrArg (g x.1.1) hx)

lemma Sound.step (h : Sound e y L bg P g) (hg : Charts e y L bg P g)
    (hd : Hol e y L bg g D.root) (hf : Pivot e y v F c) : Sound e y L bg P₁ g₁ := by
  have hv : ∀ᶠ x in Ω,Healthy L bg x.1.1 (output g x) P₁ := by
    filter_upwards [h,hg,hd,hf.speed.eventually_ne (ofReal_ne_zero.mpr hf.unit)] with x hp hg hd hh
    refine ⟨hp,hd,?_⟩
    have he := hg.partialSlot hp hd v
    rw [GraphTangent.partialRow,Tree.centralBranch_self]
    exact he ▸ hh
  filter_upwards [hf.forward.eventually hv,hf.output] with x hv he
  rwa [he]

lemma Hol.step (h : Hol e y L bg g H) (hf : Pivot e y v F c) : Hol e y L bg g₁ H := by
  filter_upwards [hf.forward.eventually h,hf.output] with x hv he
  rwa [he]

structure Section (L : Layout f l n) (B : ℝ) (y : ι→ℝ)
    (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (g : α→E→Y) (y' : ι→ℝ)
    : Prop extends Carrier L B y bg P g y' where
  sound : Sound (moving l B) y L bg P g
  retracts : Retracts L bg P g

lemma Section.empty : Section L B y bg .empty starts y :=
  ⟨Carrier.empty,.of_forall fun _ => trivial,Retracts.empty⟩

lemma Section.step [l.NeBot] (h : Section L B y bg P g y')
    (hf : Preparation L B y v F c g y') (hd : Hol (moving l B) y L bg g D.root) :
    Section L B y bg P₁ g₁ y' :=
  ⟨h.toCarrier.step hf,h.sound.step h.charts hd (hf.extensions 0).1.pivot,h.retracts.step⟩

end Hilbert16.Flags.RealProfile


