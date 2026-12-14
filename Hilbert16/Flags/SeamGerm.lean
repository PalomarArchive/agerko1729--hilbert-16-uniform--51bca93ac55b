module

public import Hilbert16.Flags.Variations.Origin
public import Hilbert16.Flags.DeckRoute

@[expose] public section

/-! At the last stage there is no angular interpolation. Agreement
on the real line determines the entire horizontal analytic germ. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Complexify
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

variable {d k : ℕ} {ψ : β→ℂ→ι→ℂ} {ha : Tendsto a m l} {A p ε : ℝ}
local notation "𝒟" => restored P L bg a ha d k φ ψ

lemma germ_of_axis {G H : ℂ→ι→ℂ} {u : ℝ} (hg : AnalyticAt ℂ G u) (hh : AnalyticAt ℂ H u)
    (he : G ∘ ofReal =ᶠ[𝓝 u] H ∘ ofReal) : G =ᶠ[𝓝 (u:ℂ)] H := by
  have ht : Tendsto ofReal (𝓝[≠] u) (𝓝[≠] (u:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto u).mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] u,t ≠ u) fun t hu => ofReal_injective.ne hu⟩
  apply (hg.frequently_eq_iff_eventually_eq hh).mp
  by_contra! hn
  obtain ⟨t,ht,he⟩ := ((ht.eventually hn).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ht he

omit [Fintype ι] in
lemma route_last (D₀ : L.Deck m ι) (base : β × ℂ→Point n Y) :
    D₀.route bg ε base (n+1) = D₀.raw bg (Fin.last n) := by
  have he : D₀.shift bg ε (n+1)=D₀.row (Fin.last n) := by
    funext x t i
    unfold shift fullBlend
    rw [stageBlend,dite_eq_left (Nat.lt_succ_self n),ite_eq_left (Nat.lt_succ_self n)]
    rfl
  simp only [route,actual,raw,he]

lemma Rows.germ (h : (𝒟).Rows bg B A p d) (hp : SeamJets m B y φ) :
    ∀ᶠ x in late m B,(𝒟).row (Fin.last n) x.1 =ᶠ[𝓝 (x.2.re:ℂ)] φ x.1 := by
  filter_upwards [h.axis,hp.regular] with x hx hp
  exact germ_of_axis hx.1 hp.1 (hx.2.trans (.of_forall fun u => predict_axis d (φ x.1) u))

end Hilbert16.Flags.Layout.Deck


