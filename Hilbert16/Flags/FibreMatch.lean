module

public import Hilbert16.Flags.FibreAligned
public import Hilbert16.Flags.FibreControl

@[expose] public section

/-! At a selected position the raw row is the regained
independent input. The geometric master is a high-order
shift of the same input. -/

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

variable [l.NeBot] {D : L.Deck (l ×ˢ m) ι} {A M p R₀ U q s ε δ η : ℝ}
    {T : L.Roaming (l ×ˢ m) A R₀ U q 0} {t : ℕ} {π : γ→β}
open Moving TargetFamily
local notation "𝓤" => SProd.sprod m (atTop : Filter ℝ)
local notation "𝓣" => Moving.fibre T a
local notation "ρ" => (fun x => Deck.shift D bg ε 0 (a,π x))
local notation "P₀" => aligned X bg ρ


variable {pilot : β→ℂ→ι→ℂ}
local notation "𝒜" => (Prod.fst : α × β→α)
local notation "ℬ" => (Prod.snd : α × β→β)
local notation "τ" => (tendsto_fst : Tendsto 𝒜 (SProd.sprod l m) l)
local notation "𝒟" => restored P L bg 𝒜 τ r k (state g 𝒜 (pilot ∘ ℬ)) (pilot ∘ ℬ)
local notation "η₀" => (fun x => Deck.shift 𝒟 bg ε 0 (a,π x))
local notation "X₀" => aligned X bg η₀
local notation "p₀" => (fun x => ((a,π x),z x))

theorem Landing.fixed_match (h : P.Landing bg y X φ d) (hi : pilot ∘ π=ψ)
    (hπ : Tendsto π μ m) (ha : θ =ᶠ[μ] (fun _ => a)) (ht : Tendsto u μ atTop)
    (hf : (𝒟).ForwardAt bg T ε r a) (hg : Retracts L bg P g) (hS : State (fixed a) y g y 0)
    (hc : L.FreezeContext M y bg) (hd : k+2 ≤ d) (hr : r ≤ k) :
    X.Shift X₀ r ∧ (∀ i,(𝒟).raw bg i ∘ p₀ =ᶠ[μ] P.regained bg X i) := by
  have hi' (x) : pilot (π x)=ψ x := congrFun hi x
  have he : Tendsto (fun x => (π x,z x)) μ (m ×ˢ onward) :=
    hπ.prodMk (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ht,tendsto_comap_iff.mpr h.seed.height⟩)
  have hu := h.restored ha ht hg hS hd
  have hσ (x) : (𝒟).seed (a,π x) = predict r (χ x) := by
    change predict r (g a ∘ RealProfile.arc (pilot (π x))) = predict r (g a ∘ RealProfile.arc (ψ x))
    rw [hi']
  constructor
  · obtain ⟨C,hC⟩ := hf.gap
    refine h.shifted hc.analytic ?_ (hu.mono fun _ h => h.1) (by omega) (C:=C) ?_
    · filter_upwards [he.eventually hf.axis] with x hx
      change η₀ x ∘ ofReal =ᶠ[𝓝 (u x)] (𝒟).seed (a,π x) ∘ ofReal at hx
      rw [hσ] at hx
      exact hx.trans (.of_forall fun _ => predict_axis _ _ _)
    filter_upwards [he.eventually hC] with x hx
    change ‖η₀ x (z x) - (𝒟).seed (a,π x) (z x)‖ ≤ _ at hx
    rwa [hσ] at hx
  intro i
  filter_upwards [hu,ha] with x hu ha
  change L.jointPoint bg a (z x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a (z x,predictFrom k (g a ∘ RealProfile.arc (pilot (π x))) (pilot (π x)) (z x))))) = _
  rw [hi']
  change L.jointPoint bg a (z x,
    P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a (z x,predictFrom k (χ x) (ψ x) (z x))))) = _
  rw [hu.2,show a=θ x from ha.symm];rfl

end Hilbert16.Flags.Layout.Profile
