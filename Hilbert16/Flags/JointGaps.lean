module

public import Hilbert16.Flags.JointDefect

@[expose] public section

/-! The inductive gap estimate on all double regions.
The radius used in the trial family is small enough to carry both
old transition tests and their two active regions. -/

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

open scoped ComplexConjugate
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
local notation "𝒯" => (T.sweep bg v (R s))
include hg hs

theorem Origin.overlap_discs (h : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hps : p ≤ (s:ℝ)) (he : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.overlap A p i δ) (R s) ≤ (𝒯).overlap A (p+1) i U := by
  have ht (i : Fin (n+1)) := h.discs_le (i:=i) (v:=v) hg hs hA hp hps he
  filter_upwards [ht i,ht (prev i)] with δ h₁ h₂
  exact le_inf ((discs.mono_base inf_le_left).trans h₁) ((discs.mono_base inf_le_right).trans h₂)

theorem Gaps.extend {bounds : ℝ → ℝ} (ha : P.Moves L bg y A p v D F bounds) (hr : P.Gaps L bg y A (p+1) bounds)
    (hj : P.PivotGaps L bg y A (p+1) D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    (P.step v D).Gaps L bg y A p bounds := by
  obtain ⟨a,ha',hA'⟩ := hr
  obtain ⟨b,hb',hB'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  obtain ⟨s,h₀,d,hd,hs',hD⟩ := ((eventually_ge_atTop (a+b+w)).and ha).exists
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  refine ⟨d,hs'.trans_le hd,?_⟩
  intro β m B T φ h i hi
  have ht := h.previous.lower hs' hd
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' _ _ (hh.lower ha' (by omega)) i hi
  have h₂ := hB' _ _ (hh.lower hb' (by omega)) i hi
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [ht.overlap_discs (i:=i) (v:=v) hg hs hA hp hps hε.1,hD T φ h i,hD T φ h (prev i)]
    with δ hδ hi hj
  exact (hi.mono inf_le_left).pair (hj.mono inf_le_right) (h₂.mono hδ) (h₁.mono hδ)

end Profile
end Hilbert16.Flags.Layout
