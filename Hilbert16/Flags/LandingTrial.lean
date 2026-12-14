module

public import Hilbert16.Flags.ProfileLanding

@[expose] public section

/-! A sufficiently small change of the independent scalar
parameter belongs to the same active layer with an enlarged margin. -/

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
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : 0 ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
local notation "Z" => (T.sweep bg v (R d))

include hc hA hp hd in
theorem Landing.discs_le (h : P.Landing bg y T φ d) (hu : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.part A p i δ) (R d) ≤ (Z).part A (p+1) i U := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hm : ∀ᶠ x in m,R d x ≤ 1*|(request d (φ x) (T.place x) (T.ord x)).place.im|^(d+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  filter_upwards [TestPath.small_parameters (half_pos hu)] with δ hδ
  exact h.target.part_discs hC hc.analytic hc.symm v hm hA hp (lt_add_one p) hd hδ.1.le (hδ.2.trans_lt (half_lt_self hu))

include hc hA hp hd in
theorem Landing.carries (h : P.Landing bg y T φ d) (he : Carries T A p i e) :
    Carries Z A (p+1) i (discs e (R d)) := by
  intro δ hδ
  have hh := h.discs_le (v:=v) (i:=i) hc hA hp hd hδ
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact (discs.mono_base (he t ht)).trans hh

include hc hA hp hd in
theorem Landing.probe (h : P.Landing bg y T φ d) (he : Carries T A p i e)
    {κ : Type} {μ : Filter κ} {g : κ→β} {f' : κ→ℂ}
    (hg : Tendsto g μ e) (ht : ∀ᶠ x in μ,‖f' x‖ ≤ R d (g x)) :
    ∀ δ>0,Tendsto (fun x => (g x,f' x)) μ ((Z).part A (p+1) i δ) := by
  have hm : Tendsto (fun x => (g x,f' x)) μ (discs e (R d)) := by
    intro S hS
    exact ((hg.eventually (discs.every.mp hS)).and ht).mono fun _ h => h.1 _ h.2
  exact fun δ hδ => hm.mono_right (h.carries hc hA hp hd he δ hδ)

end Profile
end Hilbert16.Flags.Layout
