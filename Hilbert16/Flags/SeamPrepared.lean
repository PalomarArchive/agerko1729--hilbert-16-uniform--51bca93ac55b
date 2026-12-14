module

public import Hilbert16.Flags.SeamConditions
public import Hilbert16.Flags.Intrinsic.PreparedDeck

@[expose] public section

/-! Each large buffer can test every prescribed finite accuracy
with an interpolation order chosen before the inputs. -/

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

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

local notation "profiles" => Accepts L bg P g b y y S E'

variable {u' : ℝ} {U₁ : ι→ℂ}


def Adequate (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (M : ℝ) :=
  ∀ R₀ q : ℝ,2 ≤ q → ∃ U > q, ∃ p > U, ∃ B₀ ≥ R₀+2, ∃ N : ℕ, ∃ hU : 2 ≤ U,
    ∀ᶠ A in atTop,∃ r : ℕ,∀ᶠ k in atTop,Accepts L bg P g b y y S E' M A B₀ p R₀ U q r k N hU

def StableTests (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y)) (M : ℝ) :=
  ∀ R₀ q : ℝ,2 ≤ q → ∃ U > q, ∃ p > U, ∃ B₀ ≥ R₀+2, ∃ N : ℕ, ∃ hU : 2 ≤ U,p ≤ (N:ℝ) ∧
    ∀ᶠ A in atTop,∀ᶠ r in atTop,∀ᶠ k in atTop,Stability L bg P g b y y S E' M A B₀ p R₀ U q r k N hU

theorem StableTests.adequate (h : StableTests L bg P g b y S E' M) (hc : L.FreezeContext M y bg)
    (hg : ∀ B,Carrier L B y bg P g y) (hp : Prepared P L bg y) (hr : P.Reflects y) :
    Adequate L bg P g b y S E' M := by
  intro R₀ q hq
  obtain ⟨U,hU,p,hp',B,hB,N,hu,hN,hs⟩ := h R₀ q hq
  refine ⟨U,hU,p,hp',B,hB,N,hu,?_⟩
  filter_upwards [hs,hp.data hc hr B p (hu.trans hp'.le) N hN] with A hs hd
  obtain ⟨r,hs,hd⟩ := (hs.and hd).exists
  refine ⟨r,?_⟩
  filter_upwards [hs,hd] with k hs hd
  intro β m _ a ha φ hφ
  have hv := hd ha ((hg (B+2)).fromPilot (hφ _) ha).1
  exact ⟨hv,hs ha hφ hv⟩

omit [l.NeBot] in
theorem Adequate.opens (h : Adequate L bg P g b y S E' M) : OpenTests L bg P g b y y S E' := by
  intro R₀
  obtain ⟨U,hU,p,hp,B₀,hB,N,hu,hs⟩ := h R₀ 2 le_rfl
  refine ⟨R₀,le_rfl,U,2,hu,le_rfl,hU,Filter.Eventually.frequently ?_⟩
  filter_upwards [hs] with A hs
  obtain ⟨r,hs⟩ := hs
  obtain ⟨k,hk⟩ := hs.exists
  exact ⟨M,B₀,p,r,k,N,hB,hp,hk⟩

theorem Pivotal.prepared (hv : Pivotal L bg P g b y v S E' J D) (hc : L.FreezeContext M y bg)
    (h : Adequate L bg P g b y S E' M) : PivotPrepared P L bg y (lift v) D := by
  intro B u hu
  obtain ⟨U,hq,p,hp,B₀,hB,N,hU,hs⟩ := h (back B D) (u+2) (by linarith)
  have hu' : u+1 < u+2 := by linarith
  filter_upwards [hs,EdgeTest.eventually hc hU hv.fits (back B D),eventually_ge_atTop (0:ℝ)] with A hs he hA
  obtain ⟨r,hs⟩ := hs
  obtain ⟨k,ht,hk⟩ := (hs.and (eventually_ge_atTop r)).exists
  refine ⟨Profile.Revisits.of_packets hc.analytic hc.symm hA hu ?_,
    Profile.Residual.of_packets hc.analytic hc.symm hA hu ?_,Profile.PivotGaps.of_packets hc.analytic hc.symm hA hu ?_⟩
  · refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,h₂,_⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh
    exact ⟨r,k,_,p,by linarith,h₀,hk,le_rfl,h₁,h₂⟩
  · intro a
    obtain ⟨k,ht,hk,ha⟩ := (hs.and ((eventually_ge_atTop r).and (eventually_ge_atTop a))).exists
    refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,_,h₂,_⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh.previous
    exact ⟨r,k,_,u+1,lt_add_one u,h₀,hk,ha,le_rfl,h₁,(hv.analytic B).origin (hv.sections B).retracts hh.previous,h₂⟩
  · refine ⟨k+2,by omega,?_⟩
    intro β m _ B' T φ hh
    obtain ⟨h₀,h₁,_,_,h₂⟩ := hv.packet hu hu' hq hp le_rfl hB le_rfl ht he hh
    exact ⟨r,k,_,u+1,lt_add_one u,h₀,hk,le_rfl,h₁,h₂⟩

end Hilbert16.Flags.RealProfile

