module

public import Hilbert16.Flags.Intrinsic.FolioOperation

@[expose] public section

/-! Holomorphic presentation on a separate filter of real
axis probes. This filter may include unbounded displacements
of the free coordinates. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ)))
  {U V : Tree D.n (ι→ℂ) (D.n+1)} {F H : B.X × B.Y → ℂ} {f : B.Scalar}

def OnAxis (U : Tree D.n (ι→ℂ) (D.n+1)) := P.Fits U ∧ ∀ᶠ a in s,AnalyticAt ℂ U.root a

def AxisRead (F : B.X × B.Y → ℂ) := ∃ U,P.OnAxis s U ∧ U.root ∘ P.view =ᶠ[B.nearby] F

lemma AxisRead.constant (c : ℂ) : P.AxisRead s (fun _ => c) := by
  let U := Panels.constant D.n (ι→ℂ) c (D.n+1)
  have he : U.root = fun _ => c := Panels.constant_root _
  exact ⟨U,⟨Fits.constant P c,by rw [he];exact .of_forall fun _ => analyticAt_const⟩,by rw [he];rfl⟩

variable {P s}

lemma AxisRead.congr (hf : P.AxisRead s F) (he : F =ᶠ[B.nearby] H) : P.AxisRead s H :=
  ⟨_,hf.choose_spec.1,hf.choose_spec.2.trans he⟩

lemma AxisRead.add (hf : P.AxisRead s F) (hg : P.AxisRead s H) : P.AxisRead s (F+H) := by
  obtain ⟨U,⟨hu,hU⟩,he⟩ := hf
  obtain ⟨V,⟨hv,hV⟩,hh⟩ := hg
  refine ⟨_,⟨hu.add hv,?_⟩,?_⟩
  · rw [Tree.plus_root]
    exact (hU.and hV).mono fun _ h => h.1.add h.2
  rw [Tree.plus_root]
  exact he.add hh

lemma AxisRead.mul (hf : P.AxisRead s F) (hg : P.AxisRead s H) : P.AxisRead s (F*H) := by
  obtain ⟨U,⟨hu,hU⟩,he⟩ := hf
  obtain ⟨V,⟨hv,hV⟩,hh⟩ := hg
  refine ⟨_,⟨hu.mul hv,?_⟩,?_⟩
  · rw [Tree.product_root]
    exact (hU.and hV).mono fun _ h => h.1.mul h.2
  rw [Tree.product_root]
  exact he.mul hh

variable (P s)

def axisRing : B.GermRing where
  ring :=
    { carrier := {f | P.AxisRead s (Complex.ofReal ∘ f)}
      zero_mem' := AxisRead.constant P s 0
      one_mem' := AxisRead.constant P s 1
      neg_mem' := fun hf => ((AxisRead.constant P s (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (AxisRead.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (AxisRead.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => AxisRead.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => AxisRead.constant P s c

structure AxisTests : Prop where
  real : ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar},P.OnAxis s U →
    U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f → ∃ O,G.SeamTests U P.ρ O f
  controls : ∀ {U : Tree D.n (ι→ℂ) (D.n+1)} {O : Set (ComplexSpace B.Y)},P.OnAxis s U →
    O ∈ 𝓝 (incline B.Y B.b) → U.Cleared (P.ρ '' O) 0 →
    Tendsto U.root s (𝓝 (U.centerValue P.center)) ∧ ∀ S ∈ 𝓝 (U.centerValue P.center),
    ∀ᶠ t in P.m,(P.regs t).EndsIn (P.ρ '' O) ∧ (P.regs t).Excludes U ∧ (P.regs t).Inside S U

variable {P s}
lemma axis_le : (P.axisRing s).ring ≤ P.algebra.ring := by
  rintro f ⟨U,hU,he⟩;exact ⟨U,hU.1,he⟩

theorem AxisTests.reports (h : P.AxisTests s) : G.Reports (P.axisRing s) := by
  intro f hf
  obtain ⟨U,hU,he⟩ := Box.GermRing.mem hf
  exact (h.real hU he).choose_spec.report

theorem AxisTests.bounded (h : P.AxisTests s) (hf : f ∈ (P.axisRing s).ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U ∧ U.Clean ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      Tendsto U.root s (𝓝 (c:ℂ)) ∧ ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨U,hu,he⟩ := hf
  obtain ⟨O,ho⟩ := h.real hu he
  have hv : U.centerValue P.center = c := ho.value ht
  have hc := ho.trim (Box.bounded_of_limit ht)
  obtain ⟨ht,hh⟩ := h.controls hu ho.radial.near hc
  rw [hv] at ht hh
  obtain ⟨J,hj,hl⟩ := hu.1.legal
  refine ⟨U.settle,⟨⟨⟨J,hj,hl.settle⟩,?_⟩,hu.2⟩,U.settle_clean,he,by rwa [Tree.settle_centerValue],ht,fun S hs => ?_⟩
  · filter_upwards [hu.1.eventually hl,hh univ univ_mem] with t hu hh
    exact (hh.2.1.settle hu hc hh.1).checked
  filter_upwards [hh S hs] with t hh
  exact hh.2.2.settle hc hh.1

end Hilbert16.Insertion.StateGraph.Folio
