module

public import Hilbert16.Flags.ProfilePulse
public import Hilbert16.Flags.Intrinsic.PreparedDeck

@[expose] public section

/-! Uniform scalar excursions for every restored graph.
The two neighbouring levels share a common projection. -/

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

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))

def Pulses (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (B A p : ℝ) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) :=
  ∀ᶠ s : ℕ in atTop, ∃ d ≥ s,0 < s ∧
    ∀ {β : Type} {m : Filter β} (T : L.TargetFamily m B («Y»:=ι→ℂ)) (φ : β → ℂ → Y),
      (P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,P.Pulse bg T v D F i s x

variable [l.NeBot] (hc : L.FreezeContext M y bg)
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
include hc hF

theorem Restorable.pulses (ha : (P.step v D).Restorable L bg y A p k (fun _ => B))
    (hr : P.Restorable L bg y A (p+1) r (fun _ => B)) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    P.Pulses L bg y B A p v D F := by
  obtain ⟨a,ha',hA'⟩ := hr (r+1)
  obtain ⟨w,hw⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (a+w+r+1)] with s h₀
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨d,hd,hd'⟩ := ha (s+1)
  refine ⟨d+s,by omega,by omega,?_⟩
  intro β m T φ h i
  have ht := h.previous.lower (by omega : 0<s) (by omega)
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' (B:=0) _ _ (hh.lower ha' (by omega)) i
  obtain ⟨ε,hε,h₁⟩ := ((TestPath.small_parameters one_pos).and h₁).exists
  filter_upwards [ht.discs_le (i:=i) (v:=v) hc.analytic hc.symm hA hp hps hε.1,
    hd' (B:=0) T φ (h.lower hd (by omega)) i] with δ hδ hd
  exact Pulse.of_trial hF (ht.seed.height.mono_left part_le)
    (by omega : r < s+1) (by omega : s < s+1) hd (h₁.filter_mono hδ)

theorem prepared_pulses (h : Prepared P L bg y) (hr : Prepared (P.step v D) L bg y) (hp : 2 ≤ p) :
    ∀ᶠ A in atTop,P.Pulses L bg y B A p v D F := by
  filter_upwards [eventually_ge_atTop (0:ℝ),h B (p+1) (by linarith),hr B p hp] with A hA h hr
  exact Restorable.pulses hc hF hr.choose_spec.1 h.choose_spec.1 hA hp

end Profile
end Hilbert16.Flags.Layout
