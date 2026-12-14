module

public import Hilbert16.Insertion.AlgebraCore
public import Hilbert16.Insertion.JetTest.Motion
public import Hilbert16.Insertion.InverseRates

@[expose] public section

/-! A projection whose free part is linear and whose bounded
ordinary part is in the differential algebra controls all mixed jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

def AffineCore (l : Filter V) (f : V → E) : Prop :=
  ∃ (L : V →L[ℝ] E) (g : V → E), Core l g ∧ f = fun z => L z + g z

theorem AffineCore.linear (L : V →L[ℝ] E) : AffineCore l L :=
  ⟨L,_,Core.const 0,funext fun _ => (add_zero _).symm⟩

theorem AffineCore.analytic (h : AffineCore l f) : ∀ᶠ z in l, AnalyticAt ℝ f z := by
  obtain ⟨L,_,hc,rfl⟩ := h
  exact hc.analytic.mono fun _ hz => (L.analyticAt _).add hz

theorem AffineCore.motion [CompleteSpace E] (h : AffineCore l f)
    {ι : Type*} {r : Filter ι} {U : ι → ℝ} {x : ι → V} (hx : Tendsto x r l) (hu : Tendsto U r atTop) :
    JetTest.Motion r U x f := by
  obtain ⟨L,g,hg,rfl⟩ := h
  have hl : JetTest.Motion r U x L := by
    refine ⟨Eventually.of_forall fun _ => Eventually.of_forall fun _ => L.differentiableAt,?_⟩
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [he]; exact fun k => JetRate.const hu L
  have hh : JetTest.Rates r U x 0 g := fun _ => hg.rate hx hu
  exact hl.add hu hh.motion

theorem AffineCore.block [CompleteSpace H] (L : V →L[ℝ] E) {u : V → H} (h : Core l u) :
    AffineCore l (fun z => (L z,u z)) :=
  ⟨L.prod 0,_,h.map (ContinuousLinearMap.inr ℝ E H),funext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm⟩

theorem AffineCore.post [CompleteSpace E] (h : AffineCore l f) (L : E →L[ℝ] H) : AffineCore l (L ∘ f) := by
  obtain ⟨M,g,hg,rfl⟩ := h
  exact ⟨L.comp M,_,hg.map L,funext fun _ => L.map_add _ _⟩

theorem AffineCore.along [CompleteSpace E] [CompleteSpace H] (h : AffineCore l f)
    (ht : Tendsto f l q) (hg : Core q g) : Core l (g ∘ f) := by
  obtain ⟨L,_,hc,rfl⟩ := h
  exact hg.along L hc ht

def BoundedRoots (l : Filter V) (u : V → ℝ) :=
  ∀ k : ℕ, 0 < k → ∃ g, g^k = u ∧ Core l g

theorem BoundedRoots.core {u : V → ℝ} (h : BoundedRoots l u) : Core l u := by
  obtain ⟨g,rfl,hg⟩ := h 1 one_pos
  rwa [pow_one]

theorem BoundedRoots.along [CompleteSpace E] {u : E → ℝ} (h : BoundedRoots q u)
    (hf : AffineCore l f) (ht : Tendsto f l q) : BoundedRoots l (u ∘ f) := by
  intro k hk
  obtain ⟨v,he,hv⟩ := h k hk
  exact ⟨v ∘ f,congrArg (· ∘ f) he,hf.along ht hv⟩

theorem System.Roots.boundedRoots {α : Type} {D : System α} {u} (h : D.Roots u) (y) :
    BoundedRoots (D.box.drift ×ˢ 𝓝 y) u := by
  intro k hk
  obtain ⟨v,he,hv⟩ := h k hk
  exact ⟨v,funext fun z => (he z).2,hv y⟩

end Hilbert16.Insertion
