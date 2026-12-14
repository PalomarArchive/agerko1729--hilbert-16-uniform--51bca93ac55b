module

public import Hilbert16.Flags.Variations.SingleVisits
public import Hilbert16.Flags.Variations.CommonFlanks
public import Hilbert16.Flags.SeamEnds
public import Hilbert16.Flags.SeamSurvey
public import Hilbert16.Flags.OutwardVisit
public import Hilbert16.Flags.SystemOrder

@[expose] public section

/-! The registered moving tests and corresponding fixed tests
form a traversal on every clean equation of the panel. -/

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

structure Voyage (D₀ : L.Deck m ι) (x : β × ℂ→Point n Y) (ht : D₀.Data bg y' M A B₀ p r N)
    (T : L.Roaming m A R₀ U q 0) (ε : ℝ)
    (S : Set (Deck.SampleSet L bg y')) (E' : Set (TestPath.FixedSet L bg y')) : Prop where
  small : ε∈Ioc (0:ℝ) (1/5)
  back : R₀ ≤ B₀
  low : 2 ≤ U
  room : U < p
  site : D₀.At bg ε T
  bounds : D₀.Bounds bg y' A B₀ p U ε r
  charges : D₀.Charges bg A B₀ p ε
  sample : ht.packet x ∈ S
  paths : ∀ᶠ a in m,∃ f : OnPath (D:=D₀) (T:=T) (ε:=ε) (bg:=bg) (y:=y') x a,f.packet ht low x ∈ E'

variable [m.NeBot]
    {ht : (restored P L bg a ha r k (state g a φ) φ).Data bg y' M A B₀ p r N}
    (h : Voyage (restored P L bg a ha r k (state g a φ) φ) (base L bg a φ b) ht T ε S E')
include h
lemma Voyage.outward : T.OutwardTest (Outward.mixed S E') W X :=
  h.bounds.outward h.site h.back ht h.room h.charges X₀ h.sample

lemma Voyage.side : T.SidePhase W := (h.bounds.phases h.site h.back ht h.room h.charges).2.1

lemma Voyage.traversal (hf : (C').panel.Fits J D) (hv : Pilot m B₀ y φ)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : T.Traversal W X J D :=
  h.bounds.single_traverse h.site h.back ht h.room h.low h.charges X₀ h.sample h.paths
    (hv.endpoints hb h.site h.back hj) (zero_agrees h.site) hf

omit [l.NeBot] [m.NeBot] in
lemma Voyage.trace (hv : Pilot m B₀ y φ) (hg : Carrier L B₀ y bg P g y')
    (hB : ∀ᶠ x in m,-B ≤ u x) (hs : ∀ᶠ x in m,T.stage (2*D.trimCost+1) x ≤ u x)
    (he : Agreement Λ y F H) :
    Trace T X D H (D.centerValue ∘ b) a φ u := by
  have hu : ∀ᶠ x in m,-B₀ ≤ u x := hs.mono fun x hx =>
    ((neg_le_neg h.back).trans_lt (T.back _ x)).le.trans hx
  have ht' := restored_trace (b:=b) (D:=D) h.site ht.rows hv.seam (hg.seam ha hv.seam) hu hs
    (H:=F) (.of_forall fun _ => .rfl)
  have hm : Tendsto (fun x => (x,(u x:ℂ))) m (late m B₀) :=
    late.arrives tendsto_id hu tendsto_const_nhds
  have hh : Curves m u φ y 0 :=
    ⟨hm.eventually hv.seam.regular,hv.seam.limit.comp hm,fun j hj hu => (by omega)⟩
  have hj := hh.reaches (ha.prodMk (tendsto_principal.mpr hB))
  refine ⟨ht'.reaches,ht'.terminal,?_⟩
  filter_upwards [ht'.reads,hh.regular,hj.eventually he,hh.enter (a:=a)] with x hf hφ he hs
  rw [hs] at he
  have hγ : ContinuousAt (arc (φ x)) (u x:ℂ) := continuousAt_id.prodMk hφ.1.continuousAt
  exact hf.trans (hγ.tendsto.eventually he)

omit h in
lemma clean_cleared (hc : D.Clean) (hv : D.Legal J) : D.Cleared J 0 :=
  (hc.first_zero hv).choose_spec.cleared

end Hilbert16.Flags.RealProfile



