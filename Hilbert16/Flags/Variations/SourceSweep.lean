module

public import Hilbert16.Flags.Variations.Source
public import Hilbert16.Flags.Variations.LaunchPool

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

def SupportsSweeps (P : Profile n ι) (Z : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (t : PanelGate l) :=
  ∀ A B p d k,2≤p → t.Enables A B p d k → ∃ M,L.FreezeContext M y bg ∧ M≤A ∧
    P.Sender Z E G A B p k (t.anchors A B p)

variable {t : PanelGate l} {J : Set (ι→ℂ)} (hc : L.FreezeContext M y bg)
    (ho : P.OrdinaryReady (lift y)) (hs : P.Safety R) (hv : P.Limited R v)
    (hr : (Outward.triple Z E G).Fewer R) (hT : P.SupportsSweeps Z E G t)
include ho hs hv hr hT

theorem SourcedAt.launch (h : P.SourcedAt L bg y t i a b tag e) :
    P.Launch Z E G i v a b tag e := by
  obtain ⟨A,B,p,d,k,hp,he,m,T,φ,h⟩ := h
  obtain ⟨M,hc,hA,hS⟩ := hT A B p d k hp he
  exact hS.launch h.landing ho hs hv hr hc hA hp h.anchors h.upper h.lower h.large h.growth
    h.before h.after h.same h.margin

variable {Z' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)} {G' : Set (L.RaySet bg y)}
local notation "𝓡'" => (Outward.triple Z' E' G')
include hc
theorem SourceSet.sweep (h : P.SourceSet Z' E' G' t) (hl : (𝓡').Linked) (hj : j ∈ (𝓡').edge i.val) :
    P.Sweep R i v j (discs j.l (radiusAt i ∘ j.before)) := by
  obtain ⟨ha,s,ht⟩ := hl _ _ hj
  rcases hj.1 with hi|⟨k,hk,hp⟩
  · obtain ⟨τ,hτ⟩ := h.inner i _ hi
    exact (hτ.launch ho hs hv hr hT).sweep hc hr ha.1 ht
  have he := Fin.ext hk
  subst k
  refine Launch.projected hc ?_ hr ht hp
  exact fun e he => (h.pool _ _ he).launch ho hs hv hr hT

omit hs hv hr in
theorem SourceSet.differentiate (h : P.SourceSet Z E G t) (hl : (𝓡).Linked)
    (hp : P.valid L bg ((𝓡).observed hc) J) (hs : P.Safety ((𝓡).observed hc))
    (hv : P.Limited ((𝓡).observed hc) v) (hy : lift y ∈ J) {q : ℕ} (hq : q≤n+1) :
    ((𝓡).observed hc).panel.Differentiates J ((P.motion L bg v).sense L bg) (P.motion L bg v).atTip q :=
  differentiate_sweeps hc (hl.observed hc) (Register.watches_observed hc) hp hs ho hy
    (fun _ _ hj => ⟨_,h.sweep hc ho hs hv ((𝓡).extra_observed hc) hT hl hj⟩) hq

end Hilbert16.Flags.Layout.Profile
