module

public import Hilbert16.Insertion.FractionRebuild

@[expose] public section

/-! A regular factor on the full product filter. This condition
survives passage to a derivative centre, where the selected
ordinary inputs may move off their original sequence. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {D E : Chart} {f g : D.Scalar}

def JointFactor (D : Chart) (f : D.Scalar) :=
  ∃ (a : Exponent D.n) (c : ℝ), c ≠ 0 ∧ Tendsto (D.W.normalize a f) D.box.ranges (𝓝 c)

namespace JointFactor

theorem monomial (h : JointFactor D f) : D.Monomial f :=
  let ⟨a,_,hc,ht⟩ := h
  ⟨a,stable_of_limit ht hc⟩

theorem of_signed {K : GraphRules} (h : D.Monomial f) (hf : K.Signed D f) : JointFactor D f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨T,_,ht⟩ := ha.first (hf.normalize a).asymptotic
  exact ⟨T.order,_,ht,T.limit.self_of_nhds⟩

theorem of_limit {c : ℝ} (hc : c ≠ 0) (h : Tendsto f D.box.ranges (𝓝 c)) : JointFactor D f := by
  refine ⟨0,c,hc,?_⟩
  rwa [D.W.normalize_zero]

theorem weight (a : Exponent D.n) : JointFactor D (D.W.monomial a) :=
  ⟨a,1,one_ne_zero,tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (div_self (D.W.pos _ _).ne').symm)⟩

theorem congr (h : JointFactor D f) (he : f =ᶠ[D.box.ranges] g) : JointFactor D g := by
  obtain ⟨a,c,hc,ht⟩ := h
  exact ⟨a,c,hc,ht.congr' (he.mono fun z hz => congrArg (· / D.W.monomial a z) hz)⟩

theorem mul (h : JointFactor D f) (k : JointFactor D g) : JointFactor D (f*g) := by
  obtain ⟨a,c,hc,ht⟩ := h
  obtain ⟨b,d,hd,he⟩ := k
  refine ⟨a+b,c*d,mul_ne_zero hc hd,(ht.mul he).congr' (Eventually.of_forall fun z => ?_)⟩
  simp only [Scales.normalize,D.W.add,Pi.mul_apply,Pi.div_apply,div_mul_div_comm]

theorem pull {p : E.box.X × E.box.Y → D.box.X × D.box.Y} (h : JointFactor D f)
    (ht : Tendsto p E.box.ranges D.box.ranges) (hw : ∀ a, JointFactor E (D.W.monomial a ∘ p)) :
    JointFactor E (f ∘ p) := by
  obtain ⟨a,c,hc,hu⟩ := h
  exact ((of_limit hc (hu.comp ht)).mul (hw a)).congr (Eventually.of_forall fun _ =>
    div_mul_cancel₀ _ (D.W.pos _ _).ne')

end JointFactor
end Hilbert16.Insertion
