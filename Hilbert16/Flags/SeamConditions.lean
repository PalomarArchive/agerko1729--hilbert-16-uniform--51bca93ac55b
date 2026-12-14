module

public import Hilbert16.Flags.SeamReports
public import Hilbert16.Flags.SeamPacket

@[expose] public section

/-! The same interpolating pilot tests the pivot, its linearization
and its jump. The required jet order is independent of the input. -/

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


variable {T : L.TargetFamily m B («Y»:=ι→ℂ)}
local notation "ψ" => Profile.interpolant y T φ d
local notation "χ" => state g (TargetFamily.anchor T) ψ

omit [l.NeBot] in
lemma Hol.origin (hh : Hol Λ y L bg g D.root) (hg : Retracts L bg P g)
    (h : P.Origin bg y T φ d) :
    ∀ᶠ x in m,AnalyticAt ℂ (D.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),φ x (T.place x).re) := by
  have he : Tendsto (fun x => (T.anchor x,(T.place x).re)) m (moving l B) :=
    h.far.prodMk (tendsto_principal.mpr T.lower)
  have hs := origin_curves h
  filter_upwards [(hs.reaches he).eventually hh,hs.enter (a:=T.anchor),hg.axis h] with x hx he hr
  rw [output,he] at hx
  change AnalyticAt ℂ (D.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),g (T.anchor x) ((T.place x).re,φ x (T.place x).re)) at hx
  have hr' := mem_of_mem_nhds hr
  simp only [Function.comp_apply] at hr'
  rwa [hr'] at hx

structure Pivotal (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (b : Y→Y) (y v : ι→ℝ)
    (S : Set (Deck.SampleSet L bg y)) (E' : Set (TestPath.FixedSet L bg y))
    (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  sections : ∀ B,Section L B y bg P g y
  analytic : ∀ B,Hol (moving l B) y L bg g D.root
  terminal : AnalyticAt ℂ b (lift y)
  targets : b ⁻¹' J ∈ 𝓝 (lift y)
  fits : (Outward.single S E').panel.Fits J D
  clean : D.Clean
  zero : D.centerValue (b (lift y))=0
  tests : P.Checks (Outward.single S E') (lift v) D

lemma Pivotal.packet [m.NeBot] (hv : Pivotal L bg P g b y v S E' J D)
    (hu : 2 ≤ u) (hu' : u+1 < q) (hq : q < U) {hU : 2 ≤ U} (hp : U < p)
    (hb : back B D ≤ R₀) (hs : R₀+2 ≤ B₀) (hd : k+2 ≤ d)
    (ht : profiles M A B₀ p R₀ U q r k N hU) (he : EdgeTest S E' D A R₀ U)
    (h : P.Origin bg y T φ d) :
    u ≤ (r:ℝ) ∧ (∀ᶠ x in m,Contact (k+2) (χ x) (φ x) (T.place x).re) ∧
      P.Checked (h.packet χ r k) bg y B A p (lift v) D ∧
      (h.packet χ r k).Measured bg B A (u+1) D ∧ (h.packet χ r k).Jumps bg B A (u+1) D := by
  obtain ⟨hc,_,hg⟩ := Section.repilot h hv.sections hd
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hh (B : ℝ) := Pilot.gaussian (B:=B) hC
  obtain ⟨hd,hx⟩ := ht h.far hh
  obtain ⟨ε,T',h₀,ht'⟩ := hx.voyage hs (by linarith) hq hp (hg (r+2)) (lt_add_one (-R₀))
  have ha : AnalyticAt ℂ (D.centerValue ∘ b) (lift y) := by
    rw [Tree.center_array]
    exact (hv.fits.legal.analytic_array _ _ (show lift y ∈ b ⁻¹' J from mem_of_mem_nhds hv.targets)).comp hv.terminal
  have hz := hC.pilot T' ha
  simp only [Function.comp_apply,hv.zero] at hz
  have hB : B ≤ B₀ := by
    unfold back at hb
    have hN := Nat.cast_nonneg (α:=ℝ) (2*D.trimCost+1)
    linarith
  have hr : u+1 ≤ (r:ℝ) := by linarith [hd.room]
  refine ⟨by linarith,hc,hx.check hv.tests hB,?_⟩
  exact ht'.reports hv.fits hv.clean (hh _) (hv.sections _) (hv.analytic _)
    hv.terminal hv.targets he hz hB (by linarith) hu' hr (.of_forall (back_stage hb h₀))

end Hilbert16.Flags.RealProfile


