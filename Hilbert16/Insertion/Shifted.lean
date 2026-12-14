module

public import Hilbert16.Insertion.Motion

@[expose] public section

/-! A subsequence of shifted anchors with the same ordered scales. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {D : System α} {a : ℕ → α} {c : Y D.f}

structure Shifted (D : System α) (a : ℕ → α) (c : Y D.f) : Prop where
  active : ∀ᶠ i in atTop, a i ∈ active D.f
  fst : Tendsto (fun i => (read D.f (a i)).1) atTop D.box.free
  snd : Tendsto (fun i => (read D.f (a i)).2) atTop (𝓝 c)

namespace Shifted
variable (S : Shifted D a c)
include S

theorem free {i j} (hi : ¬D.M.dep i) (hj : ¬D.M.dep j) {R : ℝ → ℝ → Prop}
    (hr : ∀ᶠ b in map D.x atTop, R (D.M.scale i b) (D.M.scale j b)) :
    ∀ᶠ b in map a atTop, R (D.M.scale i b) (D.M.scale j b) := by
  have hu : ∀ᶠ z in D.box.free, R (z (D.index hi)) (z (D.index hj)) := hr
  exact S.fst.eventually hu

theorem motion {k : Filter α} [k.NeBot] (hk : k ≤ map a atTop) : Motion D.M k := by
  have ht : Tendsto (read D.f ∘ a) atTop (D.box.free ×ˢ 𝓝 c) :=
    S.fst.prodMk S.snd
  have hn (i : Fin (D.n+1)) : D.W.Z i.rev ∘ (read D.f ∘ a) =ᶠ[atTop] D.M.scale i ∘ a := by
    change D.node i.rev.rev ∘ _ =ᶠ[atTop] _
    rw [Fin.rev_rev]
    exact S.active.mono fun _ h => (D.spec i).2 _ h
  constructor
  · intro i
    apply Tendsto.mono_left _ hk
    rw [tendsto_map'_iff]
    exact ((D.W.grows c _).comp ht).congr' (hn i)
  · intro i j hij
    have he := ((D.W.separated c _ _ (Fin.rev_lt_rev.mpr hij)).comp_tendsto ht).congr' (hn i) (hn j)
    exact IsLittleO.of_bound fun _ hc => hk (he.bound hc)
  · intro u hu
    refine ⟨c ⟨u,hu⟩,Tendsto.mono_left ?_ hk⟩
    rw [tendsto_map'_iff]
    exact tendsto_pi_nhds.mp S.snd ⟨u,hu⟩
  · rintro i j hi hj ⟨r,hr⟩
    rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 r with h|h
    · exact h
    have he : ∀ᶠ x in k, Real.exp^[r] (D.M.scale j x) < D.M.scale i x := 
      hk (S.free hi hj (R := fun x y => Real.exp^[r] y < x) h)
    obtain ⟨_,h₁,h₂⟩ := (hr.and he).exists
    exact (h₁.not_gt h₂).elim
  · intro i j hi hj h
    exact IsLittleO.of_bound fun r hr => hk (S.free hi hj (R := fun x y => ‖Real.log x‖ ≤ r * ‖y‖) (h.bound hr))

theorem subseq : ∃ σ : ℕ → ℕ, StrictMono σ ∧ D.f.Decided (map (a ∘ σ) atTop) := by
  let u := Ultrafilter.of (map a atTop)
  have hu : (u : Filter α) ≤ map a atTop := Ultrafilter.of_le _
  have ht := S.motion hu
  obtain ⟨σ,hm,hh⟩ := (ht.saturated.records ht.valid).extract hu
  exact ⟨σ,hm,(hh inferInstance).2⟩

end Shifted
end Hilbert16.Insertion
