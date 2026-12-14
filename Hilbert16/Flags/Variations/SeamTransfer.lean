module

public import Hilbert16.Flags.Variations.Secured
public import Hilbert16.Flags.DeckData

@[expose] public section

/-! Restriction of forward ranges and transfer of seam
jets to the restored row. -/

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


theorem late.mono (hB : B ≤ B') : late m B ≤ late m B' :=
  inf_le_inf_right _ (inf_le_inf_left _ (principal_mono.mpr fun _ hx => (neg_le_neg hB).trans hx))

omit [l.NeBot] in
theorem SolvedTrace.mono (h : SolvedTrace P L bg a m B' y φ ψ) (hB : B ≤ B') :
    SolvedTrace P L bg a m B y φ ψ := by
  have ht := late.mono (m:=m) hB
  obtain ⟨r,hr,K,hK,h₁⟩ := h.pilot.disc
  exact ⟨⟨h.seam.regular.filter_mono ht,h.seam.limit.mono_left ht,fun k hk => (h.seam.jets k hk).mono_left ht⟩,
    ⟨⟨r,hr,K,hK,h₁.filter_mono ht⟩,h.pilot.real.filter_mono ht,h.pilot.offset.filter_mono ht⟩,
    h.trace.filter_mono ht⟩

omit [l.NeBot] in
theorem SeamJets.transfer (h : SeamJets m B y φ)
    (he : ∀ᶠ x in Ω,AnalyticAt ℂ (ψ x.1) x.2.re ∧ ψ x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] φ x.1 ∘ ofReal) :
    SeamJets m B y ψ := by
  refine ⟨?_,h.limit.congr' (he.mono fun _ h => h.2.eq_of_nhds.symm),fun k hk => (h.jets k hk).congr' ?_⟩
  · filter_upwards [he,h.regular] with x hx hy
    refine ⟨hx.1,?_⟩
    filter_upwards [hx.2,hy.2] with u hu hr
    change ψ x.1 u=φ x.1 u at hu
    rw [hu];exact hr
  filter_upwards [he,h.regular] with x hx hy
  exact ((Contact.axis (k:=k) hx.1 hy.1 hx.2).agrees k le_rfl).symm

omit [l.NeBot] in
theorem Rows.seamJets (h : (R).Rows bg B A p d) (hu : SeamJets m B y φ) :
    SeamJets m B y ((R).row (Fin.last n)) := by
  refine hu.transfer ?_
  filter_upwards [h.axis] with x hx
  exact ⟨hx.1,hx.2.trans (.of_forall fun t => predict_axis d (φ x.1) t)⟩

end Hilbert16.Flags.Layout.Deck

