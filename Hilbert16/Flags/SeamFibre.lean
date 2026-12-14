module

public import Hilbert16.Flags.SeamRegister
public import Hilbert16.Flags.FibreTests
public import Hilbert16.Flags.RequestFilter

@[expose] public section

/-! A whole batch of independent parameters retains the
moving estimates while the first index is fixed and the
real position moves along the resulting ray. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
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

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒜" => (Prod.fst : α × β→α)
local notation "ℬ" => (Prod.snd : α × β→β)
local notation "𝓤" => SProd.sprod l m
local notation "Φ" => (φ ∘ ℬ)
local notation "τ" => (tendsto_fst : Tendsto 𝒜 𝓤 l)
local notation "𝒟" => restored P L bg 𝒜 τ r k (state g 𝒜 Φ) Φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
local notation "Λ" => moving l B
local notation "X₀" => base L bg 𝒜 Φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

local notation "profiles" => Accepts L bg P g b y y' S E'

variable {u' : ℝ} {U₁ : ι→ℂ}


variable [m.NeBot]
    {ht : (restored P L bg (Prod.fst : α × β→α) (tendsto_fst : Tendsto Prod.fst (l ×ˢ m) l)
      r k (state g Prod.fst (φ ∘ Prod.snd)) (φ ∘ Prod.snd)).Data bg y' M A B₀ p r N}

structure FamilyVoyage (D₀ : L.Deck (l ×ˢ m) ι) (x : (α × β) × ℂ→Point n Y) (ht : D₀.Data bg y' M A B₀ p r N)
    (T : L.Roaming (l ×ˢ m) A R₀ U q 0) (ε : ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop
    extends Voyage D₀ x ht T ε S E' where
  first : D₀.a=Prod.fst
  held : D₀.Held bg A B₀ p ε r
  batches : D₀.Batches bg y' r

omit [m.NeBot] in
lemma Carrier.batches (h : Carrier L B y bg P g y') (hr : 0 < r)
    (hs : SeamJets m B y φ) (hc : L.FreezeContext M y' bg) : (𝒟).Batches bg y' r := by
  refine Deck.batches hr hc.analytic rfl ?_
  filter_upwards [h.fixedStates (r+2)] with a ha
  exact (Batch.of_seam hs (r+2)).state ha

lemma FamilyVoyage.fibres (h : FamilyVoyage 𝒟 X₀ ht T ε S E') :
    ∀ᶠ a in l, OnFibre (D:=𝒟) (T:=T) (ε:=ε) (bg:=bg) (y:=y') X₀ a :=
  h.bounds.fibres h.site h.back ht h.room h.charges X₀ h.held h.batches h.first

omit [l.NeBot] [m.NeBot] in
lemma FamilyVoyage.same (h : FamilyVoyage 𝒟 X₀ ht T ε S E') :
    ∀ᶠ a in l, ∀ᶠ x in m ×ˢ (atTop : Filter ℝ),(T.fibre a).a x = a :=
  Moving.outer (seam_anchors h.site)

lemma Access.family {hU : 2 ≤ U} (h : Access 𝒟 X₀ ht R₀ U q hU S E')
    (hg : Carrier L B₀ y bg P g y') (hv : Pilot m B₀ y φ)
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming 𝓤 A R₀ U q 0,T.d=(fun _ => s) ∧ FamilyVoyage 𝒟 X₀ ht T ε S E' := by
  have hv' := hg.rays τ (tendsto_snd.eventually (hv.rays (r+2)))
  obtain ⟨ε,T,hd,he,hv'⟩ := h.held_voyage hr hq hu hp hv' hs
  exact ⟨ε,T,hd,hv',rfl,he,hg.batches (by have := ht.reserve;omega) hv.seam ht.context⟩

lemma Accepts.family {hU : 2 ≤ U} (h : profiles M A B₀ p R₀ U q r k N hU)
    (hg : Carrier L B₀ y bg P g y') (hv : Gaussian.Request.Receding Q y C m) (hφ : φ=ψ)
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p) (hs : -R₀ < s) :
    ∃ ht : (𝒟).Data bg y' M A B₀ p r N,∃ ε,∃ T : L.Roaming 𝓤 A R₀ U q 0,
      T.d=(fun _ => s) ∧ FamilyVoyage 𝒟 X₀ ht T ε S E' := by
  subst φ
  have hs' : Gaussian.Request.Receding (Q ∘ ℬ) y C 𝓤 :=
    Gaussian.Request.tendsto_requests.mp (hv.requests.comp tendsto_snd)
  obtain ⟨ht,h⟩ := h τ (fun _ => Pilot.gaussian hs')
  exact ⟨ht,Access.family (φ:=ψ) h hg (Pilot.gaussian hv) hr hq hu hp hs⟩

end Hilbert16.Flags.RealProfile

