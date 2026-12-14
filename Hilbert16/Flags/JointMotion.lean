module

public import Hilbert16.Flags.JointLifted
public import Hilbert16.Flags.Variations.Guards

@[expose] public section

/-! Stability of previously certified equations and of their
regularity at the newly solved points. -/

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


open scoped ComplexConjugate
variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F i)
local notation "𝒩" => (regained (P.step v D) bg T i)
local notation "Λ" => (discs e (R s))

theorem Move.at_root (h : P.Move bg T v D F y i s e) :
    (∃ H : Site L i 𝒩 T.place e,Active H bg (lift y)) ∧ (P.step v D).Guarded L bg i 𝒩 T.place e := by
  obtain ⟨⟨J,hJ⟩,hg,-⟩ := inspected_disc h.inspected
  let g := fun x => (x,θ x)
  have ht : Tendsto g e Λ := discs.select (h.lifted.mono fun _ h => h.1)
  have hx : Γ ∘ g =ᶠ[e] 𝒩 := h.lifted.mono fun _ h => h.2.1
  exact ⟨⟨_,reindex_active ht hx .rfl hJ⟩,Guarded.reindex ht hx .rfl hg⟩

def Moves (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (A p : ℝ) (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) (bounds : ℝ → ℝ := id) :=
  ∀ᶠ s : ℕ in atTop,∃ d ≥ s,0 < s ∧
    ∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
      (φ : β → ℂ → Y),(P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
        P.Move bg T v D F y i s (T.part A p i δ)

theorem Moves.guards {bounds : ℝ → ℝ} (h : P.Moves L bg y A p v D F bounds) : (P.step v D).Guards L bg y A p bounds := by
  obtain ⟨s,d,hd,hs,h⟩ := h.exists
  exact ⟨d,hs.trans_le hd,fun T φ hφ i => (h T φ hφ i).mono fun _ h => h.at_root⟩

theorem Restorable.moves {bounds : ℝ → ℝ} [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (ha : (P.step v D).Restorable L bg y A p k bounds) (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    P.Moves L bg y A p v D F bounds := by
  obtain ⟨a,ha',hA'⟩ := hr 0
  obtain ⟨b,hb',hB'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (a+b+w+r+1)] with s h₀
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨d,hd,hd'⟩ := ha (s+1)
  refine ⟨d+s,by omega,by omega,?_⟩
  intro β m B T φ h i
  have ht := h.previous.lower (by omega : 0<s) (by omega)
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' _ _ (hh.lower ha' (by omega)) i
  have h₂ := hB' _ _ (hh.lower hb' (by omega)) i
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [ht.discs_le (i:=i) (v:=v) hg hs hA hp hps hε.1,hd' T φ (h.lower hd (by omega)) i] with δ hδ ha
  exact Move.of_disc hF (ht.seed.height.mono_left part_le) (by omega : r < s+1) (by omega : s < s+1)
    ha (h₂.mono hδ) (h₁.filter_mono hδ)

end Profile
end Hilbert16.Flags.Layout
