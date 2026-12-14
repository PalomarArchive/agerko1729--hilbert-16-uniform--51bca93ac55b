module

public import Hilbert16.Flags.SeamRegister

@[expose] public section

/-! Recovery on the registered tests gives the required
Gaussian estimates for a pivot and for every finite derivative. -/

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

local notation "profiles" => Accepts L bg P g b y y' S E'

def EdgeTest (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y'))
    (D : Tree n Y (n+1)) (A R₀ U : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {q : ℝ} (T : L.Roaming m A R₀ U q 0)
    {«W» : Fin (n+1)→β × ℂ→ℂ} {«X» : ℕ→β × ℂ→Point n Y},
    Tendsto T.a m l → T.OutwardTest (Outward.mixed S E') «W» «X» → T.EdgeDecay «W» «X» 0 D le_rfl

lemma EdgeTest.eventually (hc : L.FreezeContext M y' bg) (hU : 2 ≤ U) (h : (C').panel.Fits J D) (R₀ : ℝ) :
    ∀ᶠ A in atTop,EdgeTest S E' D A R₀ U := by
  filter_upwards [Outward.common_decay (S:=Outward.mixed S E') hc hU h le_rfl R₀] with A h
  obtain ⟨V,hV,h⟩ := h
  intro β m _ q T W₁ X₁ ha hh
  exact h T (ha.eventually hV) hh

def back (B : ℝ) (D : Tree n Y (n+1)) := B+10*(2*D.trimCost+1:ℕ)+1

omit [Fintype ι] [l.NeBot] in
lemma back_stage (h : back B D ≤ R₀) (ht : T.d=(fun _ => -R₀+1)) (x : β) :
    T.stage (2*D.trimCost+1) x ≤ -B := by
  unfold back at h
  rw [Moving.stage,ht];dsimp
  linarith

lemma Accepts.test {hU : 2 ≤ U} (hp : profiles M A B₀ p R₀ U q r k N hU)
    (hg : Carrier L B₀ y bg P g y') (ha : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (hs : R₀+2≤B₀) (hu : 2≤q) (hq : q<U) (hw : U<p)
    (hf : (C').panel.Fits J D) (hc : D.Cleared J 0) (hD : back B D ≤ R₀)
    (hφ : EdgeTest S E' D A R₀ U) (he : Agreement Λ y F H) (d : ℕ) :
    Traces L B y H (D.centerValue ∘ b) d := by
  intro β m _ a Q ha' hB _ hQ
  have hv (B : ℝ) := Pilot.gaussian (B:=B) hQ
  obtain ⟨ht,hx⟩ := hp ha' hv
  obtain ⟨ε,T,h₀,h⟩ := hx.voyage hs hu hq hw (hg.gaussian_rays ha' (r+2)) (lt_add_one (-R₀))
  have hb := hB.mono (fun x hx => (back_stage hD h₀ x).trans hx)
  exact ⟨J,D,A,R₀,U,q,some 0,T,_,_,h.trace (hv _) hg hB hb he,
    h.traversal hf (hv _) ha hj,hc,h.side,hφ T (ha'.congr' ((seam_anchors h.site).mono fun _ h => h.symm)) h.outward⟩

def OpenTests (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y y' : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) :=
  ∀ R₁,∃ R₀≥R₁,∃ U q : ℝ,∃ hU : 2≤U,2≤q ∧ q<U ∧
    ∃ᶠ A in atTop,∃ M B₀ p : ℝ,∃ r k N,R₀+2≤B₀ ∧ U<p ∧ Accepts L bg P g b y y' S E' M A B₀ p R₀ U q r k N hU

theorem OpenTests.survey (h : OpenTests L bg P g b y y' S E')
    (hc : L.FreezeContext M y' bg) (hg : ∀ B,Carrier L B y bg P g y')
    (ha : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) (B : ℝ) :
    Survey L B y bg g b C' J := by
  intro D hD hE H he N
  obtain ⟨R₀,hR,U,q,hU,hq,hu,hh⟩ := h (back B D)
  obtain ⟨A,⟨M',B',p,r,k,n',hB,hp,ht⟩,hv⟩ := (hh.and_eventually (EdgeTest.eventually hc hU hD R₀)).exists
  exact ⟨N,le_rfl,Accepts.test ht (hg B') ha hj hB hq hu hp hD (clean_cleared hE hD.legal) hR hv he N⟩

end Hilbert16.Flags.RealProfile



