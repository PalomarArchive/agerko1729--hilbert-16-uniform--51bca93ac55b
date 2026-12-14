module

public import Hilbert16.Flags.DeckDisc

@[expose] public section

/-! Active tests, interior cores and the natural exponential decay
scale survive passage to nearby complex samples. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))

local notation "r" => (radius k (β:=β))
local notation "X'" => TargetFamily.reindex (TargetFamily.backOne X) (halo.root (k:=k))
local notation "Y'" => TargetFamily.reindex Y (halo.proj (k:=k))

include hg hs h h'
lemma Draft.nest (hA : 0 ≤ A) (hp : 2 ≤ p) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < δ) (i : Fin (n+1)) :
    Tendsto projectDisc (surround (D.active bg B i A p ε) Prod.snd r) (D.active bg (B+1) i A (p+1) δ) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  have hu := (h'.motion (k:=k) hg).part (i:=i) halo.root S T late.height (surround.mono_base TargetFamily.part_le)
    hA hp (lt_add_one _) hk he he' surround.base
  have ht : Tendsto projectDisc ((Y').part A (p+1) i δ) (D.active bg (B+1) i A (p+1) δ) :=
    le_inf (halo.proj.mono_left inf_le_left) (tendsto_principal.mpr TargetFamily.part_here)
  exact ht.mono_left hu

lemma Draft.carry (he : 0 ≤ ε) (he' : ε < δ) (i : Fin (n+1)) :
    ∀ᶠ t in halo m B k,t.1.2 ∈ L.targetCore (a t.1) (b t.1) B i δ →
      t.2 ∈ L.targetCore (a t.1) (b t.1) (B+1) i ε := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  exact (h'.motion hg).carry_back halo.root S T late.height he he' i

lemma Draft.cost : ∀ᶠ x in surround (e δ) Prod.snd r,(X).depthCost i x.1/4 ≤ (Y).depthCost i (projectDisc x) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  obtain ⟨T⟩ := (h'.sampling.reindex (halo.proj (k:=k))).attains hg hs
  have h₀ : Tendsto id (surround (e δ) Prod.snd r) (halo m B k) :=
    tendsto_id.mono_left (surround.mono_base TargetFamily.part_le)
  have h₂ : Tendsto Prod.fst (surround (e δ) Prod.snd r) (e δ) := surround.base
  have hh := h₂.eventually (TargetFamily.part_here («P»:=X) (A:=A) (p:=p) (i:=i) (δ:=δ))
  exact ((h'.motion hg).reindex h₀).depth ((S.backOne.reindex halo.root).reindex h₀) (T.reindex h₀)
    (i:=i) (hh.mono fun _ hx => hx.1.1.2.1) ((late.height.comp halo.root).comp h₀)

end Deck
end Hilbert16.Flags.Layout

