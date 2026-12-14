module

public import Hilbert16.Flags.DisplacementFirst

@[expose] public section

/-! A positive leading power is negligible relative to every
finite product of the scales occurring in its own charge. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify
variable {α : Type} {D : System α} {B : Box} {e : Exponent (D.n+1)} {j : Fin (D.n+1)}

def System.starts (D : System α) (j : Fin (D.n+1)) (e : Exponent (D.n+1)) :=
  0 < ofLex e j ∧ ∀ k < j,ofLex e k = 0

lemma System.starts.exists_of_pos (h : 0 < e) : ∃ j,D.starts j e := by
  obtain ⟨j,hk,hj⟩ := h
  exact ⟨j,hj,fun k h => (hk k h).symm⟩

lemma System.starts.pos (h : D.starts j e) : 0 < e := ⟨j,fun k hk => (h.2 k hk).symm,h.1⟩

lemma System.starts.subtract (h : D.starts j e) {i} (hi : D.M.dep i) (hi' : i ≤ j.rev) :
    D.starts j (e-D.logWeight i) := by
  have he (k : Fin (D.n+1)) (hk : k ≤ j) : ofLex (e - D.logWeight i) k = ofLex e k := by
    change ofLex e k - D.M.coeff i k.rev = _
    have hv : D.M.coeff i k.rev = 0 := by
      by_contra hn
      exact (not_lt_of_ge (D.M.coeff_le_child hn)) ((D.M.child_lt hi).trans_le (hi'.trans (Fin.rev_le_rev.mpr hk)))
    rw [hv,sub_zero]
  exact ⟨by rw [he j le_rfl];exact h.1,fun k hk => (he k hk.le).trans (h.2 _ hk)⟩

namespace StateGraph
variable (H : StateGraph D B) {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {y : B.Y}

def prefixLevel (j : Fin (D.n+1)) (i : {k // D.M.dep k ∧ k ≤ j.rev}) := H.W.Z i.1.rev

def PrefixDecay (j : Fin (D.n+1)) (y : B.Y) (f : B.Scalar) :=
  OffsetDecay (B.free ×ˢ 𝓝 y) (H.prefixLevel j) f

variable {H}
lemma Linked.background_limits (h : H.Linked bg) :
    ∀ᶠ y in 𝓝 B.b,∀ i,D.M.dep i → ∃ c,Tendsto (D.bg i ∘ H.state) (B.free ×ˢ 𝓝 y) (𝓝 c) := by
  apply eventually_all.mpr
  intro i
  by_cases hi : D.M.dep i
  swap
  · exact .of_forall fun _ h => (hi h).elim
  have ha : AnalyticAt ℝ (Complex.re ∘ bg i ∘ incline B.Y) B.b :=
    (Complex.reCLM.analyticAt _).comp (((h.analytic i hi).restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  filter_upwards [ha.eventually_analyticAt,Box.ordinary_near (h.agrees.filter_mono B.ranges_le_nearby)] with y ha he _
  refine ⟨_,(ha.continuousAt.tendsto.comp tendsto_snd).congr' ?_⟩
  exact he.mono fun _ h => congrArg Complex.re (h _ hi)

lemma Linked.prefix_power (h : H.Linked bg) (hs : D.starts j e) :
    ∀ᶠ y in 𝓝 B.b,H.PrefixDecay j y (H.W.monomial e) := by
  filter_upwards [h.background_limits] with y h s
  induction s generalizing e with
  | nil => simpa using H.W.small hs.pos y
  | cons i s ih =>
    obtain ⟨c,hc⟩ := h _ i.2.1
    have hv := (ih (hs.subtract i.2.1 i.2.2)).mul (Real.continuous_exp.continuousAt.tendsto.comp hc)
    rw [zero_mul] at hv
    refine hv.congr' (.of_forall fun w => ?_)
    simp only [comp_apply,List.map_cons,List.prod_cons,prefixLevel,mul_assoc,← H.scale_power i.2.1]
    ring

lemma Linked.prefix_first {f : B.Scalar} (h : H.Linked bg) (P : H.W.First f) (hs : D.starts j P.order) :
    ∀ᶠ y in 𝓝 B.b,H.PrefixDecay j y f := by
  filter_upwards [h.prefix_power hs,P.limit] with y hy hp
  exact (OffsetDecay.mul hy hp).congr (.of_forall fun w => mul_div_cancel₀ _ (H.W.pos _ _).ne')

end StateGraph
end Hilbert16.Insertion

