module

public import Hilbert16.Flags.SeamCompare
public import Hilbert16.Flags.QuantitativeSeam

@[expose] public section

/-! The uncorrected slowest logarithm provides a common
clock on moving and fixed paths. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ

variable {n : ℕ} {f : Frame α} {L : Layout f l n}


def clock (L : Layout f l n) (x : α × ℝ) := (L.anchorLog 0 x.1 * Real.exp x.2)⁻¹
lemma clock_active {a : α} {b : Fin (n+1) → ℂ → ℂ} {u : ℝ} :
    (L.realPath a b 0 u)⁻¹ = clock L (a,u) := by
  rw [show L.realPath a b 0 u = L.realPath a (fun _ _ => 0) 0 u from
    congrArg re (L.free_path_independent _ _ _ _ L.zero_free)]
  rw [L.realPath_rule _ (by intros;rfl)]
  simp [Layout.realRule,Layout.slow,L.zero_free,clock]

lemma clock_moving [l.NeBot] (L : Layout f l n) (B : ℝ) : Tendsto (clock L) (moving l B) (𝓝 0) := by
  have h : Tendsto (fun x : α × ℝ => L.anchorLog 0 x.1) (moving l B) atTop :=
    (L.grows_anchorLog 0).comp tendsto_fst
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ (h.atTop_mul_const (Real.exp_pos (-B))))
  have ht : ∀ᶠ x in moving l B,-B ≤ x.2 := tendsto_snd.eventually (eventually_mem_principal (Ici (-B)))
  filter_upwards [ht,h.eventually_ge_atTop 0] with x hx hp
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hp

lemma clock_fixed {a : α} (ha : L.FixedAnchor a) : Tendsto (clock L) (fixed a) (𝓝 0) :=
  tendsto_map'_iff.mpr (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.const_mul_atTop (zero_lt_one.trans_le ha.2)))

variable [l.NeBot] (h : Comparison (moving l B) y F P N (clock L)) (hp : AnalyticAt ℂ P (lift y))
  (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
include h hp hf
theorem Comparison.both : Observes (moving l B) y F (P (lift y)) N ∧
    ∀ᶠ a in l,Observes (fixed a) y F (P (lift y)) N := by
  refine ⟨h.observes hp (clock_moving L B) hf,?_⟩
  filter_upwards [L.fixed_anchors,h.each,fixed_prod hf] with a ha h hf
  exact h.observes hp (clock_fixed ha) hf

end Hilbert16.Flags.RealProfile

