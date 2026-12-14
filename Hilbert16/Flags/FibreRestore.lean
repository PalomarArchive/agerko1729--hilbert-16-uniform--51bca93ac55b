module

public import Hilbert16.Flags.FibreLocate
public import Hilbert16.Flags.FibreMatch
public import Hilbert16.Flags.FibreEmbed
public import Hilbert16.Flags.SeamFibre

@[expose] public section

/-! Recovery of the exact row values from a receding family
on a single previously prepared trajectory. -/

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


variable {b : (ι→ℂ)→ι→ℂ} [m.NeBot]
local notation "H₀" => RealProfile.base L bg 𝒜 (pilot ∘ ℬ) b
local notation "Z" => (fun j => focus a (Deck.route 𝒟 bg ε H₀ j))
local notation "b₀" => locate X π


omit [m.NeBot] in
lemma Landing.embeds (h : P.Landing bg y X φ d) (hi : pilot ∘ π=ψ)
    (hπ : Tendsto π μ m) (ha : θ =ᶠ[μ] (fun _ => a)) (ht : Tendsto u μ atTop)
    (hf : (𝒟).ForwardAt bg T ε r a) (hg : Retracts L bg P g) (hS : State (fixed a) y g y 0)
    (hc : L.FreezeContext M y bg) (hd : k+2 ≤ d) (hr : r ≤ k)
    (hA : M ≤ A) (hp : 2 ≤ p) (hq : p<q) (hr' : p ≤ (r:ℝ))
    (h₀ : T.d=(fun _ => s))
    (hm : OnFibre (D:=𝒟) (T:=T) (ε:=ε) (bg:=bg) (y:=y) H₀ a) : Embeds P bg X b p 𝓣 Z b₀ := by
  obtain ⟨h₁,h₂⟩ := h.fixed_match hi hπ ha ht hf hg hS hc hd hr
  have hv {δ η:ℝ} (hd : 0 ≤ δ) (he : δ < η) (hη : η ≤ 1) (i) (t) :=
    locate_active ha ht hπ h₀ hf h hc h₁ hA hp hq hr' hd he hη i t
  refine ⟨rfl,?_,?_,?_,fun hd he hη i t => hv hd he hη i t⟩
  · filter_upwards [hπ.eventually hf.master,ha] with x hm ha
    exact hm.1.trans ha.symm
  · obtain ⟨C,hC⟩ := h.seed.recedes
    filter_upwards [hC.accurate,ha] with x hx ha
    change L.jointPoint bg a (z x,b (pilot (π x) (z x))) = L.jointPoint bg (θ x) (z x,b (w x))
    rw [ha,show pilot (π x) = ψ x from congrFun hi x,
      show ψ x (z x)=w x from (Q x).hits y 1 one_ne_zero hx]
  intro i
  obtain ⟨η,hη,he⟩ := ((TestPath.small_parameters one_pos).and (hm.read i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have hv := hv hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη.2 i 0
  filter_upwards [hv.eventually he,(h₂ i).filter_mono (show X.part A p i δ ≤ μ from inf_le_left)] with x he h₂
  exact he.eq_of_nhds.trans h₂

end Hilbert16.Flags.Layout.Profile


