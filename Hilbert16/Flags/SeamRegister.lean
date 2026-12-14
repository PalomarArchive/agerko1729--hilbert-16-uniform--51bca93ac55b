module

public import Hilbert16.Flags.SeamVoyage

@[expose] public section

/-! A moving test with fixed initial abscissa can be extracted
from the restored data as soon as the corresponding moving
and fixed records are accepted. -/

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
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

structure Access (D₀ : L.Deck m ι) (x : β × ℂ→Point n Y) (ht : D₀.Data bg y' M A B₀ p r N)
    (R₀ U q : ℝ) (hU : 2 ≤ U)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop where
  sample : ht.packet x ∈ S
  paths : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ T : L.Roaming m A R₀ U q 0,
    D₀.At bg ε T → D₀.Bounds bg y' A B₀ p U ε r → D₀.Charges bg A B₀ p ε →
    ∀ᶠ a in m,∀ f : OnPath (D:=D₀) (T:=T) (ε:=ε) (bg:=bg) (y:=y') x a, f.packet ht hU x ∈ E'

theorem Access.held_voyage [m.NeBot] {hU : 2 ≤ U}
    {ht : (𝒟).Data bg y' M A B₀ p r N}
    (h : Access 𝒟 X₀ ht R₀ U q hU S E')
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p)
    (hv : ∀ᶠ x in m,RayJets y' (state g a φ x) (r+2)) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming m A R₀ U q 0,T.d=(fun _ => s) ∧ (𝒟).Held bg A B₀ p ε r ∧ Voyage 𝒟 X₀ ht T ε S E' := by
  have ht' := ht.transport hp hr hq hu (fun _ => s) (fun _ => hs)
  obtain ⟨ε,he,hf,hh,T,hm,hd,h₀,h₁,h₂,_⟩ :=
    ((TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)).and (h.paths.and (ht.holds.and ht'))).exists
  have hR : R₀≤B₀ := by linarith
  have hk : 0<r := by have := ht.reserve;omega
  have hA' : (𝒟).Reaches bg y' r := Deck.reaches hk ht.analytic rfl hv
  have h₃ := h₁.profiles h₀ hR ht hp h₂ X₀ hh hA'
  refine ⟨ε,T,hd,hh,he,hR,hU,hp,h₀,h₁,h₂,h.sample,?_⟩
  filter_upwards [h₃,hf T h₀ h₁ h₂] with x hx hf
  exact ⟨hx,hf hx⟩

theorem Access.voyage [m.NeBot] {hU : 2 ≤ U}
    {ht : (𝒟).Data bg y' M A B₀ p r N}
    (h : Access 𝒟 X₀ ht R₀ U q hU S E')
    (hr : R₀+2 ≤ B₀) (hq : 2 ≤ q) (hu : q < U) (hp : U < p)
    (hv : ∀ᶠ x in m,RayJets y' (state g a φ x) (r+2)) (hs : -R₀ < s) :
    ∃ ε,∃ T : L.Roaming m A R₀ U q 0,T.d=(fun _ => s) ∧ Voyage 𝒟 X₀ ht T ε S E' := by
  obtain ⟨ε,T,hd,_,ht⟩ := h.held_voyage hr hq hu hp hv hs
  exact ⟨ε,T,hd,ht⟩

def Accepts (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (M A B₀ p R₀ U q : ℝ) (r k N : ℕ) (hU : 2 ≤ U) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→Y},
    (∀ B,Pilot m B y φ) →
    let H := restored P L bg a ha r k (state g a φ) φ
    ∃ ht : H.Data bg y' M A B₀ p r N,Access H (base L bg a φ b) ht R₀ U q hU S E'

def Stability (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (M A B₀ p R₀ U q : ℝ) (r k N : ℕ) (hU : 2 ≤ U) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→Y},
    (∀ B,Pilot m B y φ) →
    let H := restored P L bg a ha r k (state g a φ) φ
    ∀ ht : H.Data bg y' M A B₀ p r N,Access H (base L bg a φ b) ht R₀ U q hU S E'

end Hilbert16.Flags.RealProfile



