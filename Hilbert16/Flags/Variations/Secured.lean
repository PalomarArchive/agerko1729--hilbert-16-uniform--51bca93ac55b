module

public import Hilbert16.Flags.Variations.Origin
public import Hilbert16.Flags.Variations.Guards
public import Hilbert16.Flags.Variations.MirrorRow

@[expose] public section

/-! A common finite order for all decks. Accuracy is requested
both to the draft order and to the uniqueness radius order. -/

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


structure Secured (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (a : β → α) (ha : Tendsto a m l) (d k : ℕ) (φ ψ : β → ℂ → Y) (B A p : ℝ) (y : ι → ℝ) : Prop
    extends Restoring P L bg a ha d k φ ψ B A p y where
  reaches : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Reached P L bg a ha d k φ ψ B A p i δ

omit [l.NeBot] in
theorem secured_target {z : ℝ} (hz : e ≤ (T).part A q i z)
    (hu : ∀ᶠ x in (T).part A q i z,P.Accurate bg (T) i r (max d r) x)
    (hg : P.Guarded L bg i (P.regained bg (T) i) (T).place ((T).part A q i z)) :
    AtTarget P L bg a ha d k φ ψ B A p i δ ∧ Reached P L bg a ha d k φ ψ B A p i δ := by
  have hu' := hu.filter_mono hz
  have he : e ≤ Ω := inf_le_left
  have ht := (late.height.mono_left he).abs
  rw [abs_zero] at ht
  have hc : P.Guarded L bg i ((R).raw bg i) Prod.snd e := Guarded.reindex (tendsto_id.mono_left hz) .rfl .rfl hg
  refine ⟨⟨hu'.mono fun _ h => ⟨_,h.1⟩,⟨1,?_⟩,hc⟩,?_⟩
  · filter_upwards [hu',ht.eventually_le_const one_pos] with x hx ht
    rw [one_mul]
    exact hx.2.trans (pow_le_pow_of_le_one (abs_nonneg _) ht (show d+3 ≤ max d r+3 by omega))
  filter_upwards [hu',ht.eventually_le_const one_pos] with x hx ht
  exact ⟨_,hx.1,hx.2.trans (pow_le_pow_of_le_one (abs_nonneg _) ht (show r+3 ≤ max d r+3 by omega))⟩

include hc hA hp hd in
theorem secure {bounds : ℝ → ℝ} (hq : p < q) (hr : P.Restorable L bg y A q r bounds) (hg : P.Guards L bg y A q bounds) :
    ∃ k₀ ≥ d,∀ k ≥ k₀,∀ {β : Type} {m : Filter β} {B : ℝ} {φ ψ : β → ℂ → Y}
      {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (bounds B) y φ ψ → Secured P L bg a ha d k φ ψ (bounds B) A p y := by
  obtain ⟨s,hs,hr⟩ := hr (max d r)
  obtain ⟨t,ht,hg⟩ := hg
  refine ⟨max d (max s t),le_max_left ..,?_⟩
  intro k hk β m B₀ φ ψ a ha h
  let B := bounds B₀
  let D := restored P L bg a ha d k φ ψ
  let Q := D.scene bg B (fun x => predictFrom k (φ x) (ψ x))
  have hQ : P.Origin bg y Q (φ ∘ Prod.fst) k := h.origin hc (by omega)
  have hu (i : Fin (n+1)) : ∀ᶠ δ in 𝓝[>] (0:ℝ),AtTarget P L bg a ha d k φ ψ B A p i δ ∧
      Reached P L bg a ha d k φ ψ B A p i δ := by
    obtain ⟨z,hz,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
      ((hr (B:=B₀) Q _ (hQ.lower hs (by omega)) i).and (hg (B:=B₀) Q _ (hQ.lower ht (by omega)) i))).exists
    filter_upwards [TestPath.small_parameters (half_pos hz)] with δ hδ
    exact secured_target (h.active hc hA hp hd (by omega) hq hδ.1.le (hδ.2.trans_lt (half_lt_self hz))) h₁ h₂.2
  exact ⟨⟨h.seam,h.pilot,fun i => (hu i).mono fun _ h => h.1⟩,fun i => (hu i).mono fun _ h => h.2⟩

def AdjacentGap (D : L.Deck m ι) (bg : Fin (n+1) → Y → ℂ) (B A p : ℝ) :=
  ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in D.overlap bg B i A p δ,
    ‖D.row i x.1 x.2-D.row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i (D.raw bg i x))

include hc hA hp hd in
theorem Secured.toRows (hk : d ≤ k) (hu : Secured P L bg a ha d k φ ψ B A p y)
    (hv : Secured P L bg a ha d k φ ψ (B+1) A p y) (hs : P.Reflects y) (hg : (R).AdjacentGap bg B A p) :
    (R).Rows bg B A p d :=
  hu.toRestoring.toRows hc hA hp hd hk hv.toRestoring (hu.toRestoring.reflects hc hk hs hu.reaches) hg

end Hilbert16.Flags.Layout.Deck

