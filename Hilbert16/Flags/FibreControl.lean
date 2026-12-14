module

public import Hilbert16.Flags.FibreTests

@[expose] public section

/-! The first displacement estimate is uniform across a
whole family of targets on a forward ray. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late (SProd.sprod l m) B

variable {M : ℝ} 
local notation "V" => D.shift bg

variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

open Moving RealProfile

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
attribute [local irreducible] sampleBorder


omit [l.NeBot] [m.NeBot] in
lemma forward_slice {P : (α × β) × ℂ→Prop} (h : ∀ᶠ x in Ω,P x) :
    ∀ᶠ a in l,∀ᶠ z in m ×ˢ onward,P ((a,z.1),z.2) := by
  have hh : Tendsto (fun x : α × β × ℂ => ((x.1,x.2.1),x.2.2)) (l ×ˢ (m ×ˢ onward)) Ω :=
    late.arrives (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))
      ((onward.real.comp (tendsto_snd.comp tendsto_snd)).eventually_ge_atTop (-B))
      (onward.height.comp (tendsto_snd.comp tendsto_snd))
  exact (hh.eventually h).curry

structure ForwardAt (D : L.Deck (l ×ˢ m) ι) (bg : Fin (n+1)→(ι→ℂ)→ℂ)
    (T : L.Roaming (l ×ˢ m) A R₀ U q 0) (ε : ℝ) (d : ℕ) (a : α) : Prop where
  master : ∀ᶠ x in m,T.a (a,x)=a ∧ T.b (a,x)=background bg (D.shift bg ε 0) (a,x)
  gap : ∃ C,∀ᶠ x in m ×ˢ onward,‖D.shift bg ε 0 (a,x.1) x.2 - D.seed (a,x.1) x.2‖ ≤ C*|x.2.im|^(d+3)
  axis : ∀ᶠ x in m ×ˢ onward,D.shift bg ε 0 (a,x.1) ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed (a,x.1) ∘ ofReal

include h H G he h₀
omit [m.NeBot] in
lemma Bounds.forward_at : ∀ᶠ a in l,D.ForwardAt bg T ε d a := by
  obtain ⟨C,hC,hg⟩ := he
  have hs := H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small
  filter_upwards [h.curry,forward_slice hg,forward_slice hs] with a ha hg hs
  refine ⟨ha.mono (fun x h => ⟨h.1.trans (congrFun h₀ _),h.2⟩),⟨C,?_⟩,?_⟩
  · exact hg.mono fun _ h => h 0 (.inl rfl)
  exact hs.mono fun _ h => (h 0).2

end Deck
end Hilbert16.Flags.Layout
