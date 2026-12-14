module

public import Hilbert16.Flags.Variations.Restored
public import Hilbert16.Flags.ContactBound
public import Hilbert16.Flags.ContactDrop
public import Hilbert16.Flags.Variations.RayGuard

@[expose] public section

/-! The exact-pilot seed retains the low-order predictions of
the solved seam. The same affine constraint holds nearby. -/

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


theorem PilotTrace.seeded (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (hk : d ≤ k) :
    Seeded Ω y d (φ ∘ Prod.fst) Prod.snd (uncurry ρ) := by
  obtain ⟨r,hr,K,hK,hu⟩ := h.disc
  exact (hf.exact_seed (u:=Prod.fst) (q:=Prod.snd) (a:=ψ ∘ Prod.fst) tendsto_id hr.1 hr.2 hK hu h.real k).lower hk

theorem PilotTrace.within (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in Ω,∀ᶠ z in 𝓝 x.2,predictFrom k (φ x.1) (ψ x.1) z - ψ x.1 z ∈ P.offsets := by
  filter_upwards [hf.regular,h.center,h.offset] with x hf hg hh
  have hu : ContinuousAt (ofReal ∘ re) x.2 := continuous_ofReal.continuousAt.comp continuous_re.continuousAt
  filter_upwards [hu.eventually hf.1.eventually_analyticAt,hu.eventually hg.eventually_analyticAt,
    continuous_re.continuousAt.eventually hh.eventually_nhds] with z hf hg hh
  exact predictFrom_offset hf hg hh k

structure AtTarget (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → Y) (B A p : ℝ)
    (i : Fin (n+1)) (δ : ℝ) : Prop where
  captured : ∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ∃ s,P.Capture L bg (i.val+1) (rayInput L bg i (a x.1) (predictFrom k (φ x.1) (ψ x.1)) x.2) s
  near : ∃ C,∀ᶠ x in (restored P L bg a ha d k φ ψ).active bg B i A p δ,
    ‖(restored P L bg a ha d k φ ψ).row i x.1 x.2-predictFrom k (φ x.1) (ψ x.1) x.2‖ ≤ C*|x.2.im|^(d+3)
  guarded : P.Guarded L bg i ((restored P L bg a ha d k φ ψ).raw bg i) Prod.snd
    ((restored P L bg a ha d k φ ψ).active bg B i A p δ)

structure Restoring (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → Y) (B A p : ℝ) (y : ι → ℝ) : Prop where
  seam : SeamJets m B y φ
  pilot : PilotTrace P m B φ ψ
  rows : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),AtTarget P L bg a ha d k φ ψ B A p i δ

end Hilbert16.Flags.Layout.Deck
