module

public import Hilbert16.Flags.OriginSelection

@[expose] public section

/-! A request for a nearby root may approach either by
moving the anchors or along a single prepared forward ray. -/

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


structure Landing (P : Profile n ι) (bg : Fin (n+1) → Y → ℂ) (y : ι → ℝ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (φ : β → ℂ → Y) (d : ℕ) : Prop where
  trace : ∀ᶠ x in m,∀ᶠ t : ℝ in 𝓝 (T.place x).re,P.solves (n+1) (L.jointPoint bg (T.anchor x) (t,φ x t))
  seed : Seeded m y d φ T.place T.ord
  target : T.TargetJets bg (fun x => request d (φ x) (T.place x) (T.ord x))

theorem Origin.landing (h : P.Origin bg y T φ d) : P.Landing bg y T φ d :=
  ⟨h.trace,h.seed,h.target⟩

theorem Landing.origin (h : P.Landing bg y T φ d) (hf : Tendsto T.anchor m l) : P.Origin bg y T φ d :=
  ⟨hf,h.trace,h.seed,h.target⟩

theorem Landing.lower (h : P.Landing bg y T φ d) (hk : 0 < k) (hd : k ≤ d) : P.Landing bg y T φ k :=
  ⟨h.trace,h.seed.lower hd,hk,.of_forall fun _ => rfl,.of_forall fun _ => rfl,h.target.reach⟩

theorem Landing.previous (h : (P.step v D).Landing bg y T φ d) : P.Landing bg y T φ d :=
  ⟨h.trace.mono fun _ ha => ha.mono fun _ h => h.1,h.seed,h.target⟩

theorem Landing.reindex {γ : Type} {μ : Filter γ} {π : γ→β}
    (h : P.Landing bg y T φ d) (ha : Tendsto π μ m) :
    P.Landing bg y (T.reindex ha) (φ ∘ π) d := by
  obtain ⟨C,hC⟩ := h.seed.accurate
  exact ⟨ha.eventually h.trace,⟨ha.eventually h.seed.regular,h.seed.value.comp ha,
    fun k hk hd => (h.seed.jets k hk hd).comp ha,h.seed.height.comp ha,C,ha.eventually hC⟩,
      h.target.pos,ha.eventually h.target.place,ha.eventually h.target.target,
      (ha.eventually h.target.reach).mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩⟩

theorem Landing.sweep (h : P.Landing bg y T φ d) (v : Y) :
    P.Landing bg y (T.sweep bg v (T.heightPow d)) (φ ∘ Prod.fst) d := by
  have hr : ∀ᶠ x in m,T.heightPow d x ≤ 1*|(T.place x).im|^(d+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  exact ⟨discs.base.eventually h.trace,h.seed.disc hr v,h.target.sweep v hr⟩

end Profile
end Hilbert16.Flags.Layout
