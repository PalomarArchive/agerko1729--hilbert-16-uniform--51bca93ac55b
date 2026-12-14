module

public import Hilbert16.Flags.FibreRestore
public import Hilbert16.Flags.FibreRegistered
public import Hilbert16.Flags.Intrinsic.RawTriple

@[expose] public section

/-! One delayed, registered family at each late anchor
covers every target whose jets can be repiloted in it. -/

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

variable {t₀ : PanelGate l}
    {D₀ : L.Deck (l ×ˢ m) ι} {x₀ : (α×β) × ℂ→Point n (ι→ℂ)}
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
    {B₀ q₀ : ℝ} {N : ℕ} {hU : 2≤U}
local notation "𝒯" => rawTriple L bg y P g b
attribute [local irreducible] sampleBorder


omit [l.NeBot] [m.NeBot] in
lemma Embeds.delay {drift : Option ℝ} {T₁ : L.Moving m A R₀ U q drift}
    {rows : ℕ→β × ℂ→Point n Y} {loc : γ→β × ℂ}
    (h : P.Embeds bg X b p T₁ rows loc) (j : ℕ) :
    P.Embeds bg X b p (T₁.delay j) rows loc := by
  refine ⟨h.place,h.same,h.terminal,h.row,fun hδ hη he i t => ?_⟩
  rw [T₁.delay_points]
  exact h.active hδ hη he i _

def CoversLandings (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ) (b : Y→Y)
    (p : ℝ) (d : ℕ) (V : L.RaySet bg y) :=
  ∀ {B : ℝ} {γ : Type} {μ : Filter γ} {X : L.TargetFamily μ B («Y»:=Y)} {φ : γ→ℂ→Y},
    P.Landing bg y X φ d → X.anchor =ᶠ[μ] (fun _ => V.a) → Tendsto (Complex.re ∘ X.place) μ atTop →
    ∃ π,P.Embeds bg X b p V.T V.X π

def Universal (m : Filter β) (pilot : β→ℂ→Y) (y : ι→ℝ) (d : ℕ) :=
  ∀ {γ : Type} {μ : Filter γ} {Q' : γ→Gaussian.Request ι d},
    Tendsto Q' μ (Gaussian.Request.requests y d 2) →
    ∃ π : γ→β,Tendsto π μ m ∧ pilot ∘ π=(fun x => (Q' x).path y 1 0)

theorem covers_fibres {ht : (𝒟).Data bg y M A B₀ q₀ r N}
    (h : FamilyVoyage 𝒟 H₀ ht T ε S E) (h₀ : T.d=(fun _ => s))
    (hp : 2 ≤ p) (hq : p<q) (hr : p≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d)
    (hg : RealProfile.Section L B₀ y bg P g y) (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
    (hs : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x))
    (he : t₀.Enables A R₀ U r k) (hf : RealProfile.Pilot m B₀ y pilot)
    (hf' : RealProfile.Pilot (l ×ˢ m) B₀ y (pilot ∘ ℬ)) (hu : Universal m pilot y d) :
    ∀ᶠ a in l,∃ V ∈ (𝒯).groups t₀,V.A=A ∧ V.a=a ∧ P.CoversLandings bg y b p (d+1) V := by
  have hv := generates_fibres hb hc hs hg.toCarrier hk hf hf' h
  filter_upwards [h.fibres,h.same,hv,t₀.large A R₀ U,hg.fixedStates 0,
    h.bounds.forward_at h.site ht h.held h.first] with a hm ha hv hmem hS hF
  let V := hm.packet ht h.low H₀ ha
  let t := t₀.predictor A R₀ U
  refine ⟨V.delay t,⟨V,r,k,t,hv hm ha,he,hmem,le_rfl,rfl⟩,rfl,rfl,?_⟩
  intro B γ μ X φ h' ha' ht'
  obtain ⟨π,hπ,hi⟩ := hu h'.uniform
  have hv := (h'.lower (by omega : 0 < d) (by omega)).embeds hi hπ ha' ht' hF
    hg.retracts hS ht.context hd hk ht.ample hp hq hr h₀ hm
  exact ⟨locate X π,hv.delay t⟩

end Hilbert16.Flags.Layout.Profile

