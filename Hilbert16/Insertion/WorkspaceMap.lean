module

public import Hilbert16.Insertion.Workspace

@[expose] public section

/-! Restriction from a larger independent space preserves every
recorded differential numerator, by a linear surjection. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags
variable {K : GraphRules} {B : Vertex K} {α β : Type} {D : System α} {E : System β}

theorem Slots.nonneg_mono (T : Slots D E) {a : Exponent (D.n+1)} (ha : 0 ≤ a) :
    ∃ b : Exponent (E.n+1), 0 ≤ b ∧ D.W.monomial a ∘ T.old = E.W.monomial b := by
  rcases ha.eq_or_lt with rfl|ha
  · exact ⟨0,le_rfl,by rw [D.W.one,E.W.one]; rfl⟩
  obtain ⟨b,hb⟩ := T.mono a
  refine ⟨b,?_,hb⟩
  have ht : Tendsto (T.old ∘ E.box.atHit) atTop (D.box.drift ×ˢ 𝓝 (T.split E.box.b).1) :=
    (T.drifts.comp E.box.thick.hx).prodMk ((continuous_fst.tendsto _).comp ((T.split.continuous.tendsto _).comp E.box.hy))
  have hh : Tendsto ((D.W.monomial a ∘ T.old) ∘ E.box.atHit) atTop (𝓝 0) :=
    (D.thickScales.small ha _).comp ht
  rw [hb] at hh
  exact le_of_not_gt fun hn => not_tendsto_nhds_of_tendsto_atTop ((E.W.large hn _).comp E.box.hits) _ hh

namespace Workspace
variable (W : Workspace B D) (V : Workspace B E)

structure Prefix where
  drop : V.Inputs →L[ℝ] W.Inputs
  onto : Surjective drop
  original : ∀ z, W.original (drop z) = V.original z
  ordinary : V.Ord →L[ℝ] W.Ord
  state : ∀ z, (drop z).2 = ordinary z.2
  ambient : Slots D E
  old : ∀ z, W.physical (drop z) = ambient.old (V.physical z)
  widths : ∀ u ∈ W.widths, u ∘ ambient.old ∈ V.widths

namespace Prefix
variable {W V} (h : W.Prefix V) (S : B.fields)

theorem pull {u : W.Inputs → ℝ} (hu : u ∈ W.inputs S) : u ∘ h.drop ∈ V.inputs S := by
  rcases hu with (((⟨f,hf,rfl⟩|⟨f,rfl⟩)|⟨f,hf,rfl⟩)|⟨a,ha,rfl⟩)
  · exact .inl (.inl (.inl ⟨f,hf,funext fun z => congrArg f (h.original z).symm⟩))
  · exact .inl (.inl (.inr ⟨f.comp h.ordinary,funext fun z => congrArg f (h.state z).symm⟩))
  · exact .inl (.inr ⟨_,h.widths _ hf,funext fun z => congrArg f (h.old z).symm⟩)
  obtain ⟨b,hb,he⟩ := h.ambient.nonneg_mono ha
  refine .inr ⟨b,hb,funext fun z => ?_⟩
  exact (congrFun he (V.physical z)).symm.trans (congrArg _ (h.old z).symm)

theorem raw {f : W.Inputs → ℝ} (hf : f ∈ W.ring S) : f ∘ h.drop ∈ V.ring S :=
  RawTerm.pre hf h.drop h.onto (fun _ h' => .input (h.pull S h'))

end Prefix
end Workspace
end Hilbert16.Insertion
