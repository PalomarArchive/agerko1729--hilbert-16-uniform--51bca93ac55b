module

public import Hilbert16.Flags.JointAccuracy
public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! A higher order request admits a uniformly sized family
of independent scalar trials. -/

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
variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
local notation "𝒯" => (T.sweep bg v (R s))

include hg hs in
theorem Origin.discs_le (h : P.Origin bg y T φ s)
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hps : p ≤ (s:ℝ)) (he : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.part A p i δ) (R s) ≤ (𝒯).part A (p+1) i U := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hm : ∀ᶠ x in m,R s x ≤ 1*|(request s (φ x) (T.place x) (T.ord x)).place.im|^(s+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  filter_upwards [TestPath.small_parameters (half_pos he)] with δ hδ
  exact h.target.part_discs hC hg hs v hm hA hp (lt_add_one p) hps hδ.1.le (hδ.2.trans_lt (half_lt_self he))

include hg hs in
theorem Restorable.discs {bounds : ℝ → ℝ} (hr : P.Restorable L bg y A (p+1) r bounds)
    (hj : P.Revisits L bg y A (p+1) v D bounds) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    ∃ s > r,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
      (φ : β → ℂ → Y),P.Origin bg y T φ s → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
        let E := Flags.discs (T.part A p i δ) (T.heightPow s)
        let Z := T.sweep bg v (T.heightPow s)
        P.Inspected bg Z i v D y E ∧ (∀ᶠ x in E,P.Accurate bg Z i r 0 x) := by
  obtain ⟨a,ha,ha'⟩ := hr 0
  obtain ⟨b,hb,hb'⟩ := hj
  obtain ⟨w,hw⟩ := exists_nat_gt p
  let s := a+b+w+r+1
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  refine ⟨s,by omega,?_⟩
  intro β m B T φ h i
  have hh := h.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := ha' _ _ (hh.lower ha (by omega)) i
  have h₂ := hb' _ _ (hh.lower hb (by omega)) i
  obtain ⟨ε,hε,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (h₁.and h₂)).exists
  filter_upwards [h.discs_le (i:=i) (v:=v) hg hs hA hp hps hε.1] with δ hδ
  exact ⟨h₂.mono hδ,h₁.filter_mono hδ⟩

end Profile
end Hilbert16.Flags.Layout
