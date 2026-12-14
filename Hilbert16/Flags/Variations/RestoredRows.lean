module

public import Hilbert16.Flags.Variations.RestoredSite
public import Hilbert16.Flags.Variations.AnalyticTop

@[expose] public section

/-! Once an implicit profile has been captured on the active sets,
symmetry and the adjacent-stage gap suffice to construct its deck. -/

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

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hk : d ≤ k)
    (u : Restoring P L bg a ha d k φ ψ B A p y)
    (v : AtTarget P L bg a ha d k φ ψ B A p i δ)
local notation "σ" => raw (R) bg i
local notation "X" => Site L i σ Prod.snd e
local notation "F" => row (R) i ∘ Prod.fst

open scoped ComplexConjugate
include hc hA hp hd hk u

theorem Restoring.axis (hu : Restoring P L bg a ha d k φ ψ (B+1) A p y) :
    ∀ᶠ x in Ω,AnalyticAt ℂ ((R).row (Fin.last n) x.1) x.2.re ∧
      (R).row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] (R).seed x.1 ∘ ofReal := by
  let j := Fin.last n
  obtain ⟨δ,v,H,_,_,hH⟩ := ((hu.rows j).and (hu.live hc hA hp hd hk j)).exists
  have hh := u.draft hc hp hd
  obtain ⟨C,hC⟩ := v.accurate hk hu
  exact (hh.analytic_top hc hA hp hH).and (hh.agrees_top hc hA hp (by omega) hC)

theorem Restoring.toRows (hu : Restoring P L bg a ha d k φ ψ (B+1) A p y)
    (hs : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (R).active bg B i A p δ,
      (R).row i x.1 (conj x.2) = conj ∘ (R).row i x.1 x.2)
    (hg : ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in (R).overlap bg B i A p δ,
      ‖(R).row i x.1 x.2-(R).row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i ((R).raw bg i x))) :
    (R).Rows bg B A p d := by
  refine ⟨u.axis hc hA hp hd hk hu,fun i => (u.rows i).mono fun _ v => v.accurate hk u,?_,?_,hg⟩
  · intro i
    filter_upwards [u.live hc hA hp hd hk i,hs i] with δ h hh
    obtain ⟨H,_,_,h⟩ := h
    exact (h.exp 3).regular.and hh
  intro i j
  filter_upwards [u.live hc hA hp hd hk i] with δ h
  obtain ⟨H,_,_,h⟩ := h
  exact H.defects h j 2

end Hilbert16.Flags.Layout.Deck
