module

public import Hilbert16.Flags.ProfileLanding
public import Hilbert16.Flags.SeedUniform
public import Hilbert16.Flags.SeamPacket
public import Hilbert16.Flags.RequestFilter

@[expose] public section

/-! At a prepared fixed anchor the true retraction supplies
a Gaussian pilot with matching jets and exact trial value. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => re ∘ z
local notation "w" => TargetFamily.ord X
local notation "ψ" => interpolant y X φ d
local notation "χ" => state g (fun _ => a) ψ
local notation "Q" => (fun x => request d (φ x) (z x) (w x))


lemma Landing.uniform (h : P.Landing bg y X φ (d+1)) :
    Tendsto Q μ (Gaussian.Request.requests y d 2) := by
  obtain ⟨C,hC⟩ := (h.seed.lower (Nat.le_succ d)).recedes
  refine Gaussian.Request.Receding.requests ⟨hC.value,hC.jets,hC.height,?_⟩
  filter_upwards [h.seed.regular,seed_uniform h.seed] with x hx he
  exact request_close hx.1 hx.2 he

variable (h : P.Landing bg y X φ d) (ha : X.anchor =ᶠ[μ] (fun _ => a)) (ht : Tendsto (re ∘ X.place) μ atTop)
include h

lemma Landing.curves : Curves μ u φ y (d+2) := ⟨h.seed.regular,h.seed.value,h.seed.jets⟩

include ha ht
lemma Landing.restored (hg : Retracts L bg P g) (hs : State (fixed a) y g y 0) (hk : k+2 ≤ d) :
    ∀ᶠ x in μ,Contact d (χ x) (φ x) (u x) ∧ predictFrom k (χ x) (ψ x) (z x)=w x := by
  have he : Tendsto (fun x => (a,u x)) μ (fixed a) := tendsto_map.comp ht
  have hv := h.curves
  have hr : ∀ᶠ x in μ,AnalyticAt ℂ (g a) ((u x:ℂ),φ x (u x)) := by
    filter_upwards [(hv.reaches he).eventually (eventually_all.mpr hs.field),hv.enter (a:=fun _ => a)] with x hx he
    refine AnalyticAt.pi fun j => ?_
    have hj := (hx j).1
    rw [he] at hj
    exact hj
  obtain ⟨C,hC⟩ := h.seed.accurate
  filter_upwards [ha,hr,h.trace,hv.regular,hC] with x ha hr hx hφ hC
  refine request_restored (y:=y) hφ.1 hφ.2 hC hk hr ?_
  filter_upwards [hx,hφ.2] with t hx he
  rw [ha,←he] at hx
  rw [←he]
  exact hg a (t,retract (φ x t)) hx

end Hilbert16.Flags.Layout.Profile
