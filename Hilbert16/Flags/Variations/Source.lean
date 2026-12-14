module

public import Hilbert16.Flags.Variations.Sender
public import Hilbert16.Flags.Intrinsic.RegisterTriple

@[expose] public section

/-! Data of an independent target shared by a registered pair.
They include the full exponential gap on each individual
nonterminal test, before combining the tests. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response TrialSegment Spectrum Implicit Deck TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
variable {M A B p : ℝ} {d k r : ℕ} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
  {P : Profile n ι} {v : ι→ℂ} {R : L.Register bg y} {W : Set α} {a b : β→Point n (ι→ℂ)}
local notation "𝒂" => (P.regained bg T i)
local notation "𝒃" => (P.lowerAt bg T i)
local notation "S" => (T.sweep bg v (T.heightPow k))
local notation "𝒦" => (discs e (T.heightPow k))
local notation "𝒢" => (fun x => P.arc L bg i v (a x))
local notation "Γ" => (fun x => P.swing L bg i v (b x))
attribute [local irreducible] sampleBorder

local notation "𝓦" => (height i ∘ a)
local notation "𝒅" => (discs e (radiusAt i ∘ a))
local notation "𝒆" => (eligible i a e)
local notation "𝒖" => (uncurry 𝒢)
local notation "𝒘" => (uncurry Γ)

variable [l.NeBot] {Z : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  {G : Set (L.RaySet bg y)} {tag : β→α × ℂ} {j : Junction n (ι→ℂ)}
local notation "𝓡" => (Outward.triple Z E G)
local notation "𝓣" => (Outward.together Z E G)
local notation "Ω" => TracePoint n Y (α × ℂ)
local notation "𝓜" => (discs 𝒆 (radiusAt i ∘ a))

structure Sourced (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ)
    (A p : ℝ) (k : ℕ) (W : Set α) (i : Fin (n+1)) (a b : β→X) (tag : β→α × ℂ) (e : Filter β)
    (T : L.TargetFamily m B («Y»:=Y)) (φ : β→ℂ→Y) : Prop where
  landing : P.Landing bg y T φ k
  anchors : ∀ᶠ x in m,T.anchor x ∈ W
  upper : Carries T A (p+1) i e
  lower : Carries T A (p+1) (prev i) e
  large : Tendsto (height i ∘ a) e atTop
  growth : i≠0 → SideGrowth y i a e
  gap : i≠0 → L.ExponentialGap bg i a b e
  before : a =ᶠ[e] P.regained bg T i
  after : b =ᶠ[e] P.lowerAt bg T i
  same : tag =ᶠ[e] fun x => (T.anchor x,T.place x)
  margin : i=0 → ¬ Tendsto T.anchor m l → Tendsto (T.margin 0) e (𝓝 0)

def Source (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ)
    (A B p : ℝ) (k : ℕ) (W : Set α) (i : Fin (n+1)) (a b : β→X) (tag : β→α × ℂ) (e : Filter β) :=
  ∃ (m : Filter β) (T : L.TargetFamily m B («Y»:=Y)) (φ : β→ℂ→Y),P.Sourced bg y A p k W i a b tag e T φ

def SourcedAt (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ) (t : PanelGate l)
    (i : Fin (n+1)) (a b : β→X) (tag : β→α × ℂ) (e : Filter β) :=
  ∃ A B p d k,2 ≤ p ∧ t.Enables A B p d k ∧ P.Source L bg y A B p k (t.anchors A B p) i a b tag e

structure SourceSet (P : Profile n ι) (Z : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (t : PanelGate l) : Prop where
  pool : ∀ i,∀ s ∈ Outward.allSamples Z E G i,P.SourcedAt L bg y t i s.j.before s.j.after s.tag s.j.l
  inner : ∀ i : Fin (n+1),∀ j ∈ (Outward.innerTriple Z E G).edge i.val,
    ∃ τ,P.SourcedAt L bg y t i j.before j.after τ j.l

omit [l.NeBot] in
lemma Sourced.mono {s : Filter β} (h : P.Sourced bg y A p k W i a b tag e T φ) (hs : s ≤ e) :
    P.Sourced bg y A p k W i a b tag s T φ := by
  refine ⟨h.landing,h.anchors,fun _ hδ => hs.trans (h.upper _ hδ),fun _ hδ => hs.trans (h.lower _ hδ),
    h.large.mono_left hs,?_,fun hi => (h.gap hi).mono hs,h.before.filter_mono hs,h.after.filter_mono hs,
    h.same.filter_mono hs,fun hi ht => (h.margin hi ht).mono_left hs⟩
  intro hi
  have hw := h.growth hi
  exact ⟨hw.large.mono_left hs,hw.center.mono_left hs,fun j hj _ ho => (hw.scales j hj _ ho).filter_mono hs,
    fun _ ho => (hw.cost _ ho).filter_mono hs,hw.off.filter_mono hs⟩

omit [l.NeBot] in
lemma SourcedAt.mono {s : Filter β} {t : PanelGate l} (h : P.SourcedAt L bg y t i a b tag e) (hs : s ≤ e) :
    P.SourcedAt L bg y t i a b tag s := by
  obtain ⟨A,B,p,d,k,hp,ht,m,T,φ,h⟩ := h
  exact ⟨A,B,p,d,k,hp,ht,m,T,φ,h.mono hs⟩

end Hilbert16.Flags.Layout.Profile
