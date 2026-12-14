module

public import Hilbert16.Flags.Variations.AdjacentRows
public import Hilbert16.Flags.Variations.SeamTransfer

@[expose] public section

/-! One predictor degree works for all the profiles of
a fixed incidence, including both buffered forward ranges. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
local notation "Y" => (ι→ℂ)
open Profile Response Metric
local notation "R" => restored P L bg a ha d k φ ψ
local notation "ρ" => fun x => predictFrom k (φ x) (ψ x)
local notation "e" => active (R) bg B i A p δ

local notation "T" => scene (R) bg B (ρ)
variable {q : ℝ} {r : ℕ} [l.NeBot]
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))

include hc hA hp

theorem restoredData {N:ℕ} (hN : p ≤ (N:ℝ)) (hd : p+5 ≤ (d:ℝ)) (hd' : 13+(N+3)*2 < d)
    (hq : p+1 < q) (hr : P.Restorable L bg y A q r)
    (hg : P.Guards L bg y A q) (hw : P.Gaps L bg y A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
      (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hp' : 2 ≤ p+1 := by linarith
  have hd₁ : p ≤ (d:ℝ) := by linarith
  have hd₂ : p+1 ≤ (d:ℝ) := by linarith
  obtain ⟨s,hs,h₁⟩ := restoredRows hc hA hp hd₁ (by linarith : p < q) hr hg hw hP
  obtain ⟨t,ht,h₂⟩ := restoredRows hc hA hp' hd₂ hq hr hg hw hP
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m B φ ψ a ha h
  have hB := h.mono (by linarith : B ≤ B+2)
  have hB' := h.mono (by linarith : B+1 ≤ B+2)
  obtain ⟨h₃,h₄⟩ := h₁ k (by omega) ha hB hB'
  obtain ⟨h₅,h₆⟩ := h₂ k (by omega) ha hB' (h.mono (by linarith : B+1+1 ≤ B+2))
  exact ⟨hc.analytic,hc.symm,h₃.toRestoring.draft hc hp hd₁,h₄,h₅.toRestoring.draft hc hp' hd₂,h₆,
    hc.fixed,hA,hp,hN,h₄.seamJets hB.seam,hd,hd'⟩


omit hc hA hp in
def PreparedAt (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι→ℝ) (B A p : ℝ) :=
  ∃ r,P.Restorable L bg y A p r (fun _ => B) ∧ P.Guards L bg y A p (fun _ => B) ∧
    P.Gaps L bg y A p (fun _ => B)

theorem prepared_empty : PreparedAt Profile.empty L bg y B A p :=
  ⟨0,empty_restorable,empty_guards hc.analytic hc.symm hc.fixed hA hp,empty_gaps⟩

include hd in
theorem restoredRowsAt (hq : p < q) (h₀ : PreparedAt P L bg y B A q)
    (h₁ : PreparedAt P L bg y (B+1) A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m B y φ ψ → SolvedTrace P L bg a m (B+1) y φ ψ →
      Secured P L bg a ha d k φ ψ B A p y ∧ (restored P L bg a ha d k φ ψ).Rows bg B A p d := by
  obtain ⟨_,hr,hg,hw⟩ := h₀
  obtain ⟨_,hr',hg',_⟩ := h₁
  obtain ⟨s,hs,h₁⟩ := secure hc hA hp hd hq hr hg
  obtain ⟨t,ht,h₂⟩ := adjacentRows hc hA hp hd hq hw
  obtain ⟨v,hv,h₃⟩ := secure hc hA hp hd hq hr' hg'
  refine ⟨max s (max t v),by omega,?_⟩
  intro k hk β m φ ψ a ha h hu
  have hs := h₁ k (by omega) (B:=0) ha h
  exact ⟨hs,hs.toRows hc hA hp hd (by omega) (h₃ k (by omega) (B:=0) ha hu) hP (h₂ k (by omega) (B:=0) ha h)⟩

theorem restoredDataAt {N:ℕ} (hN : p ≤ (N:ℝ)) (hd : p+5 ≤ (d:ℝ)) (hd' : 13+(N+3)*2 < d)
    (hq : p+1 < q) (h₀ : PreparedAt P L bg y B A q) (hfirst : PreparedAt P L bg y (B+1) A q)
    (h₂ : PreparedAt P L bg y (B+1+1) A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
      (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hp' : 2 ≤ p+1 := by linarith
  have hd₁ : p ≤ (d:ℝ) := by linarith
  have hd₂ : p+1 ≤ (d:ℝ) := by linarith
  obtain ⟨s,hs,h₁⟩ := restoredRowsAt hc hA hp hd₁ (by linarith : p < q) h₀ hfirst hP
  obtain ⟨t,ht,h₂⟩ := restoredRowsAt hc hA hp' hd₂ hq hfirst h₂ hP
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m φ ψ a ha h
  have hB := h.mono (by linarith : B ≤ B+2)
  have hB' := h.mono (by linarith : B+1 ≤ B+2)
  obtain ⟨h₃,h₄⟩ := h₁ k (by omega) ha hB hB'
  obtain ⟨h₅,h₆⟩ := h₂ k (by omega) ha hB' (h.mono (by linarith : B+1+1 ≤ B+2))
  exact ⟨hc.analytic,hc.symm,h₃.toRestoring.draft hc hp hd₁,h₄,h₅.toRestoring.draft hc hp' hd₂,h₆,
    hc.fixed,hA,hp,hN,h₄.seamJets hB.seam,hd,hd'⟩

end Hilbert16.Flags.Layout.Deck
