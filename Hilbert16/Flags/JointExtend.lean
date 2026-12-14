module

public import Hilbert16.Flags.JointDiscs
public import Hilbert16.Flags.JointCombine

@[expose] public section

/-! Induction step for restoration. First fix the radius of
uniqueness, then increase the input precision as needed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))


open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

theorem Restorable.extend {bounds : ℝ → ℝ} {r t : ℕ}
    (ha : P.Restorable L bg y A p t bounds) (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hi : P.Revisits L bg y A p v D bounds)
    (hz : P.Residual L bg y A p v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    ∃ s,(P.step v D).Restorable L bg y A p s bounds := by
  obtain ⟨s,hrs,hu⟩ := hr.discs hg hs hj hA hp
  obtain ⟨j,hj,hJ⟩ := hi
  refine ⟨s+1,fun k => ?_⟩
  let b := s+2+k
  obtain ⟨a,ha,hA'⟩ := ha b
  obtain ⟨c,hc,hC⟩ := hz b
  refine ⟨s+a+c+j,by omega,?_⟩
  intro β m B T φ h i
  have hm := h.previous
  filter_upwards [hu T φ (hm.lower (by omega) (by omega)) i,
    hJ T φ (hm.lower hj (by omega)) i,hA' T φ (hm.lower ha (by omega)) i,
    hC T φ (h.lower hc (by omega)) i] with δ hu hj ha hz
  exact accurate_region hrs (by omega : s+1 < b) (by omega : k < b)
    (hm.seed.height.mono_left part_le) hu.1 hu.2 hj ha hz

end Profile
end Hilbert16.Flags.Layout
