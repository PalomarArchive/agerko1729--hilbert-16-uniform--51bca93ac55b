module

public import Hilbert16.Flags.ResponseEnds

@[expose] public section

/-! Taylor data at the earlier solution are computed from
the same tree for every requested precision. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α Y : Type} {l : Filter α} {m : Filter ι} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] 
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (v : Y) (q : W → Point n Y)
  (b : Fin (n+1)) (x : ι → W) (c p : W → ℂ)
abbrev paths := L.trialPoint bg v ∘ q
local notation "σ" => paths L bg v q
abbrev lands := landing x p (paths L bg v q)
local notation "u" => lands L bg v q x p
abbrev scale := coord b ∘ (lands L bg v q x p)
local notation "𝒵" => scale L bg v q b x p
variable (hz : Tendsto (Complex.re ∘ scale L bg v q b x p) m atTop)
abbrev sweep : Probe (Point n Y) := test hz x c p (paths L bg v q)
local notation "𝒫" => sweep L bg v q b x c p hz

structure Corridor : Prop where
  domain : IsCompact J
  background : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J
  ordinary : ∀ᶠ (w : ι × ℝ) in zone m,(u w.1).2 ∈ J ∧ ((𝒫).point w).2 ∈ J
  overlap : Overlap L b u m
  motion : Nearby (b := b) (x := fun w : ι × ℝ => u w.1) (m := zone m) (𝒫).point
  width : Rate m (Complex.re ∘ 𝒵) 0 (delta x c p)

variable {L bg J v q b x c p hz} [IsScalarTower ℝ ℂ Y]
    (h : Corridor L bg J v q b x c p hz)
    {d : ℕ} {D : Tree n Y (d+1)} {S : Spectrum 1}
include h

theorem Corridor.child {i : Fin (n+1)} (hi : i.val+1=b.val) {F : Point n Y → ℂ}
    {H : RowFormula n Y} {place : ι × ℝ → ℂ} (hh : HeightBound 𝒫 place)
    (hr : ∀ N, ∃ r > 0, ∃ C, ∀ᶠ (w : ι × ℝ) in zone m,L.FrozenAt bg i F H N r
      (jetPrice i ((𝒫).point w) (place w) C) ((𝒫).point w)) :
    (𝒫).Jets (fun j => F ∘ (𝒫).sample j) := by
  have ho : Overlap L b (u ∘ Prod.fst) (zone m) := h.overlap.pull tendsto_fst
  exact ho.trial (P := 𝒫) hi rfl h.motion (.of_forall fun j => L.rebuild_balanced bg _)
    (fun j => q (x j.1)) v rfl h.domain h.background h.ordinary hh hr

theorem Corridor.source (hd : d = b.val) (hl : D.Legal J) (hs : D.support.set ⊆ S.realSupport.set)
    (ht : ∀ a,Expansion.Estimate m (Complex.re ∘ 𝒵) (sideTail b D a ∘ u) a)
    (hf : ∀ t i,i.val+1=b.val → ∃ (H : RowFormula n Y) (place : ι × ℝ → ℂ), HeightBound 𝒫 place ∧
      ∀ N,∃ r > 0,∃ C,∀ᶠ (w : ι × ℝ) in zone m,L.FrozenAt bg i (D.next t).root H N r
        (jetPrice i ((𝒫).point w) (place w) C) ((𝒫).point w)) :
    S.Source (l := m) (Z := 𝒵) x c p D.support (fields σ fun t => (D.next t).root) (D.root ∘ u) := by
  have he : Extends (fields σ fun t => (D.next t).root) σ D := fun _ _ _ => rfl
  refine he.source .rfl hs hl.unroll.1 ht fun t _ => Probe.Jets.along (hz := hz) ?_ h.width
  cases d with
  | zero =>
    exact ends L bg 𝒫 (fun j => q (x j.1)) v rfl h.domain (hl.unroll.2 t) (h.ordinary.mono fun _ hh => hh.2)
  | succ d =>
    let i : Fin (n+1) := ⟨d,by omega⟩
    obtain ⟨H,place,hh,hr⟩ := hf t i hd
    exact h.child (i := i) hd hh hr


end Hilbert16.Flags.Response
