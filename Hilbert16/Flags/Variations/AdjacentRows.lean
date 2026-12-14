module

public import Hilbert16.Flags.Variations.Secured
public import Hilbert16.Flags.Variations.Gaps

@[expose] public section

/-! Move both neighbouring regions together from the
interpolated draft to the same high-order request. -/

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

include hc hA hp hd

theorem adjacentRows {bounds : ℝ → ℝ} (hq : p < q) (hr : P.Gaps L bg y A q bounds) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (bounds B) y φ ψ →
      (restored P L bg a ha d k φ ψ).AdjacentGap bg (bounds B) A p := by
  obtain ⟨s,hs,hr⟩ := hr
  refine ⟨max d s,le_max_left ..,?_⟩
  intro k hk β m B₀ φ ψ a ha h i hi
  let B := bounds B₀
  let D := restored P L bg a ha d k φ ψ
  let Q := D.scene bg B (fun x => predictFrom k (φ x) (ψ x))
  have hQ : P.Origin bg y Q (φ ∘ Prod.fst) k := h.origin hc (by omega)
  obtain ⟨z,hz,hg⟩ := (eventually_mem_nhdsWithin.and (hr (B:=B₀) Q _ (hQ.lower hs (by omega)) i hi)).exists
  filter_upwards [TestPath.small_parameters (half_pos hz)] with δ hδ
  have hv (j) : D.active bg B j A p δ ≤ Q.part A q j z :=
    h.active hc hA hp hd (by omega) hq hδ.1.le (hδ.2.trans_lt (half_lt_self hz))
  exact hg.mono (inf_le_inf (hv i) (hv (prev i)))

theorem restoredRows (hq : p < q) (hr : P.Restorable L bg y A q r)
    (hg : P.Guards L bg y A q) (hw : P.Gaps L bg y A q) (hP : P.Reflects y) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m B y φ ψ → SolvedTrace P L bg a m (B+1) y φ ψ →
      Secured P L bg a ha d k φ ψ B A p y ∧ (restored P L bg a ha d k φ ψ).Rows bg B A p d := by
  obtain ⟨s,hs,h₁⟩ := secure hc hA hp hd hq hr hg
  obtain ⟨t,ht,h₂⟩ := adjacentRows hc hA hp hd hq hw
  refine ⟨max s t,by omega,?_⟩
  intro k hk β m B φ ψ a ha h hu
  have hs := h₁ k (by omega) ha h
  exact ⟨hs,hs.toRows hc hA hp hd (by omega) (h₁ k (by omega) ha hu) hP (h₂ k (by omega) ha h)⟩

end Hilbert16.Flags.Layout.Deck

