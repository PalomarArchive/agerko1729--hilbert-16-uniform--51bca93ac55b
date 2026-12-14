module

public import Hilbert16.Flags.Intrinsic.Folio
public import Hilbert16.Flags.Intrinsic.SeamValue

@[expose] public section

/-! The two testing obligations on a register family. The first
produces real leading terms. The second controls the central
branches whenever the formal negative orders vanish. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar}

def Tests := ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar},P.Fits U →
  U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f → ∃ O,G.SeamTests U P.ρ O f

def Controls := ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {O : Set (ComplexSpace B.Y)},P.Fits U →
  O ∈ 𝓝 (incline B.Y B.b) → U.Cleared (P.ρ '' O) 0 → ∀ S ∈ 𝓝 (U.centerValue P.center),
    ∀ᶠ t in P.m,(P.regs t).EndsIn (P.ρ '' O) ∧ (P.regs t).Excludes U ∧ (P.regs t).Inside S U

variable {P}

theorem Tests.report (h : P.Tests) (hf : f ∈ P.algebra.ring) :
    f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f) := by
  obtain ⟨U,hu,he⟩ := hf
  exact (h hu he).choose_spec.report

theorem Tests.reports (h : P.Tests) : G.Reports P.algebra :=
  fun hf => h.report (Box.GermRing.mem hf)

theorem Controls.settle (h : P.Controls) (hu : P.Fits U) {O : Set (ComplexSpace B.Y)}
    (ho : O ∈ 𝓝 (incline B.Y B.b)) (hc : U.Cleared (P.ρ '' O) 0) :
    P.Fits U.settle ∧ ∀ S ∈ 𝓝 (U.centerValue P.center),∀ᶠ t in P.m,(P.regs t).Inside S U.settle := by
  obtain ⟨J,hj,ht⟩ := hu.legal
  refine ⟨⟨⟨J,hj,ht.settle⟩,?_⟩,fun S hs => ?_⟩
  · filter_upwards [hu.eventually ht,h hu ho hc univ univ_mem] with t hu hh
    exact (hh.2.1.settle hu hc hh.1).checked
  filter_upwards [h hu ho hc S hs] with t hh
  exact hh.2.2.settle hc hh.1

theorem Tests.bounded (h : P.Tests) (hc : P.Controls) (hf : f ∈ P.algebra.ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U ∧ U.Clean ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨U,hu,he⟩ := hf
  obtain ⟨O,ho⟩ := h hu he
  have hv : U.centerValue P.center = c := ho.value ht
  obtain ⟨hd,hh⟩ := hc.settle hu ho.radial.near (ho.trim (Box.bounded_of_limit ht))
  rw [hv] at hh
  exact ⟨U.settle,hd,U.settle_clean,he,by rwa [Tree.settle_centerValue],hh⟩

end Hilbert16.Insertion.StateGraph.Folio
