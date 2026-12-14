module

public import Hilbert16.Flags.SeamCarrier

@[expose] public section

/-! Receding analytic trajectories remain admissible after
the shift by the actual root, so every inherited coordinate
needs only its old horizontal estimate. -/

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
variable {F : α→ℂ × (ι→ℂ) → ℂ} {u : β→ℝ}
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

def liftArc (v : ι→ℝ) (φ : β→ℂ→Y) (t : β→ℂ→ℂ) (x : β) (z : ℂ) := φ x z + t x z • lift v

lemma Curves.liftArc {t : β→ℂ→ℂ} (h : Curves m u φ y N)
    (ht : QuietThrough m (ofReal ∘ u) t 0 N) (hr : ∀ᶠ x in m,∀ᶠ z:ℝ in 𝓝 (u x),(t x z).im=0) :
    Curves m u (RealProfile.liftArc v φ t) y N := by
  constructor
  · filter_upwards [h.regular,ht.hol,hr] with x hx ha hr
    refine ⟨hx.1.add (ha.smul analyticAt_const),?_⟩
    filter_upwards [hx.2,hr] with z hz he
    funext j
    change ((φ x z j + t x z * (v j:ℂ)).re:ℂ) = φ x z j + t x z * (v j:ℂ)
    have hh : ((φ x z j).re:ℂ) = φ x z j := congrFun hz j
    rw [←hh,←recover he,←ofReal_mul,←ofReal_add];rfl
  · simpa only [RealProfile.liftArc,comp_apply,zero_smul,add_zero] using h.limit.add (ht.limit.smul_const (lift v))
  intro k hk hN
  have hs := (h.stops k hk hN).add ((ht.positive k hk hN).smul_const (lift v))
  rw [zero_smul,add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [h.regular,ht.hol] with x hx ha
  change _ = iteratedDeriv k (φ x + fun z => t x z • lift v) (u x:ℂ)
  have hz : AnalyticAt ℂ (fun w => t x w • lift v) (u x:ℂ) := ha.smul analyticAt_const
  change AnalyticAt ℂ (t x) (u x:ℂ) at ha
  rw [iteratedDeriv_add hx.1.contDiffAt hz.contDiffAt,
    iteratedDeriv_smul_const ha.contDiffAt]
  rfl

lemma state_lift : state g₁ a φ = state g a (liftArc v φ (readArc (root v F) a φ)) := by
  funext x z
  change g (a x) (displace v ((z,φ x z),root v F (a x) (z,φ x z))) = _
  rw [show displace v ((z,φ x z),root v F (a x) (z,φ x z)) =
    arc (liftArc v φ (readArc (root v F) a φ) x) z from Prod.ext (displace_fst _) rfl]
  rfl

lemma State.step (h : State e y g y' N) (hp : Pivot e y v F c) (hs : Senses e y v F N) :
    State e y g₁ y' N := by
  refine ⟨fun i => hp.inherit (h.field i),?_⟩
  intro i β m a u φ ha hφ
  have hi := h.quiet i ha (hφ.liftArc (v:=v) (hp.quiet hs ha hφ) ((hp.realField.arcs hφ ha).mono fun _ h => h.2))
  have he : readArc (project g₁ i) a φ = readArc (project g i) a (liftArc v φ (readArc (root v F) a φ)) :=
    congrArg (fun f : β→ℂ→Y => fun x z => f x z i) state_lift
  rw [he]
  exact hi

end Hilbert16.Flags.RealProfile


