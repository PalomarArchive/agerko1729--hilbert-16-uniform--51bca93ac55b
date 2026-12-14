module

public import Hilbert16.Realization.Shift

@[expose] public section

/-! Pointwise conditions activating both target estimates.
The left budget is overcome after one fixed shift and the
large-slope window estimate after a second one. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {i : Fin (n+1)} {G : Expansion.Level} (H : L.Passage a b i G)
  (D : L.TestPath a b A B U p drift) {ψ : ℂ → ℂ} {u : ℝ}

structure Receding (H : L.Passage a b i G) : Prop where
  forward : -H.B ≤ H.P.b
  left : 32768 ≤ Real.exp (L.realPath a b (prev i) H.P.b)
  large : ∀ u ≥ H.P.b, 64 ≤ L.realPath a b i u
  margin : ∀ u ≥ H.P.b, 32*H.ε ≤ L.realPath a b (prev i) u
  slope : ∀ u ≥ H.P.b, 100*(H.bounds.C+1) ≤ H.multiple H.steep * L.targetWeight a b i u
  center : ∀ u ≥ H.P.b, 100*(H.bounds.C+1) ≤ Real.exp (exponent H.M (1/64) (1/8)*L.gapAt a b i u)
  gain : ∀ u ≥ H.P.b, 1024 ≤ Real.exp (fixedExponent H.M*L.realPath a b i u)
  costs : ∀ w ∈ H.P.W, ∀ k, w ∈ H.bounds.E.support k →
    ∃ X W, H.bounds.E.cost k w = H.rate*W ∧
      L.CostBounds a b H.M H.K H.B (1/64) (1/8) H.steep H.rate 0 i w X W

namespace Receding

variable {H} (h : H.Receding) (hb : -B ≤ H.P.b)
include D h hb

lemma active (hu : H.P.b+10 ≤ u) : H.Active H.steep u := by
  have h₀ : H.P.b ≤ u := by linarith
  have hv := h.forward.trans h₀
  let F := L.realPath a b (prev i)
  have ha : 6*F H.P.b ≤ F u := D.advance_log _ hb hu
  have he : 32768 * Real.exp (F H.P.b) ≤ Real.exp (F u/2) := by
    refine (mul_le_mul_of_nonneg_right h.left (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hx : 16 ≤ F H.P.b := (D.rates _ _ hb).large
    change F H.P.b+F H.P.b ≤ _
    linarith
  have hh : Real.exp (F u/2) ≤ 16*L.junctionWeight a b (prev i) u :=
    (H.along.track.log _).exp_weight hv
  have hs := (H.along.side_size hv).1
  have hz : 2*Real.exp (F H.P.b) ≤ L.collarSize a b i u/8 := by linarith
  have ht : 32768 ≤ Real.exp (F H.P.b) := h.left
  refine ⟨by linarith,hv,h.margin _ h₀,by linarith,h.slope _ h₀,h.center _ h₀,h.gain _ h₀,?_,?_⟩
  · intro w hw hleft
    rw [H.side_eq]
    exact (H.along.side_bounded H.hp (H.sector _ hw) hleft.le).trans hz
  intro k w hw hk _
  obtain ⟨X,W,heq,hX⟩ := h.costs _ hw k hk
  exact ⟨X,W,H.B,hv,heq,hX⟩

lemma operate (hw : H.Wide ψ (H.P.b+10)) (hK : 2*H.span ≤ H.K) : H.Operating ψ (H.P.b+10) := by
  have hu : -H.B ≤ H.P.b+10 := by linarith [h.forward]
  refine ⟨hw,hu,fun _ hv => active D h hb hv,fun _ hv => h.large _ (by linarith),?_⟩
  intro z hz k hk
  obtain ⟨ho,ht⟩ := hw.outer z hz
  have hm := (active D h hb hz.1).mem_band ho (.inl ht)
  obtain ⟨X,W,hW,hX⟩ := h.costs _ hm k hk
  have hv := hX.tube (by have := hz.2.1; unfold height at this; linarith) (H.window_slope hu hz)
  rw [hW]
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg H.small_pos.le (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right H.small_bounds.2.2 ((Real.exp_pos _).le.trans hX.envelope)

lemma bound (hC : 2 ≤ H.C) (hK : 2*H.span ≤ H.K)
    (hS : L.SlabData a b i H.P.O ψ (-B) H.span) (hg : G.Flat)
    {z : ℂ} (hz : H.P.b+20 ≤ z.re) (hs : z ∈ D.sector i) :
    ‖G.G z‖ ≤ Real.exp (H.prefactor - H.decayRate*L.junctionWeight a b i z.re) := by
  have hw := H.wide hC hS
  have hv : H.closedWindow (H.P.b+10) ⊆ H.closedWindow (max (-B) (-H.B)) := fun w h₁ =>
    ⟨(max_le hb h.forward).trans (by linarith [h₁.1]),h₁.2⟩
  have hO := operate D h hb ⟨fun _ hz => hw.outer _ (hv hz),fun _ hz => hw.hol _ (hv hz),
    fun _ hz => hw.real_error _ (hv hz),fun _ hz => hw.imag_error _ (hv hz)⟩ hK
  have hu : -H.B ≤ z.re := by linarith [h.forward]
  have hb' : -B ≤ H.P.b+10 := by linarith
  have hh := D.advance_log i hb' (show H.P.b+10+10 ≤ z.re by linarith)
  have hm := h.large (H.P.b+10) (by linarith)
  have hd := H.atPoint hO (z := z) (by linarith) (by linarith)
    (H.short_outer hS hs.1 hu hs.2.1) ⟨hu,hs.2.1.trans hC,hs.2.2⟩ (hs.2.1.trans (by norm_num))
  rcases hd with ⟨⟨h₁⟩⟩ | ⟨⟨h₁⟩⟩
  · exact h₁.bound hg
  · exact h₁.bound hg

end Receding
end Hilbert16.Flags.Layout.Passage
