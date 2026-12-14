module

public import Hilbert16.Insertion.ProgramPath

@[expose] public section

/-! Every field produced by the recorded steps is in the signed
algebra. Visibility may be increased without changing the program. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y : Vertex K} {S : X.fields} {U : Y.fields} {L : HitFloor}
  {σ : ℕ → ℕ} {g : Y.points → X.points}

def Vertex.available (X : Vertex K) (S : X.fields) := ∀ f ∈ S, f ∈ K.algebra X.chart

namespace Program
variable (h : Program K X L S Y U σ g)
include h

theorem transfer {J : HitFloor} (hv : J.Visible L.r) : Program K X J S Y U σ g := by
  induction h generalizing J with
  | evaluate X _ S T he => exact .evaluate _ _ _ _ fun f hf => (he f hf).transfer hv
  | sub X _ S σ hs => exact .sub _ _ _ σ hs
  | param X _ S P hp => exact .param _ _ _ P hp
  | slot X _ S P hp ht => exact .slot _ _ _ P hp (ht.transfer (hv.pull P.inc.tendsto_atTop))
  | root X _ S hf ht hit hh he hp => exact .root _ _ _ (hf.transfer hv) ht hit hh he hp
  | append hs _ _ ih ik => exact .append hs (ih hv) (ik (hv.pull hs.tendsto_atTop))
  | germ _ he ih => exact .germ (ih hv) he

theorem available (T : K.Differential) (W : K.WidthRules) (V : K.Parameters) :
    X.available S → Y.available U := by
  induction h with
  | evaluate X L S T' he =>
    intro h f hf
    have h₀ := GraphRules.Signed.intro X.graph X.good (K.algebra X.chart).zero_mem
    exact ((he f hf).signed T W h₀ fun u hu => .intro X.graph X.good (h u hu)).mem
  | sub X L S σ hs =>
    intro h f hf
    change f ∈ K.algebra (X.graph.sub σ hs).chart
    rw [(K.subseq X.graph X.good σ hs).2]
    exact h f hf
  | param X L S P hp =>
    rintro h _ ⟨f,hf,rfl⟩
    exact (V X.graph X.good P).2 f (h f hf)
  | slot X L S P hp _ =>
    obtain ⟨_,hw,ht⟩ := W.insert X.graph X.good _ P
    rintro h _ (rfl | ⟨f,hf,rfl⟩)
    · exact hw
    exact ht f (h f hf)
  | root X L S _ _ _ _ _ hp =>
    rintro h _ ⟨f,hf,rfl⟩
    exact hp f (h f hf)
  | append _ _ _ ih ik => exact fun ht => ik (ih ht)
  | germ _ _ ih => exact ih

theorem pull (W : K.WidthRules) (V : K.Parameters) :
    ∀ f ∈ K.algebra X.chart, f ∘ g ∈ K.algebra Y.chart := by
  induction h with
  | evaluate => exact fun _ h => h
  | sub X L S σ hs => exact fun _ h => ((GraphRules.Signed.intro X.graph X.good h).sub σ hs).mem
  | param X _ _ P _ => exact (V X.graph X.good P).2
  | slot X _ _ P _ _ => exact (W.insert X.graph X.good _ P).2.2
  | root _ _ _ _ _ _ _ _ hp => exact hp
  | append _ _ _ ih ik => exact fun f hf => ik _ (ih f hf)
  | germ _ he ih => exact fun f hf => W.germ (ih f hf) (he.fun_comp f)

end Program
end Hilbert16.Insertion
