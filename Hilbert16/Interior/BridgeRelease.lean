module

public import Hilbert16.Interior.BridgeCode
public import Hilbert16.Continuation.Reduction

@[expose] public section

/-! # Enlarged equations in polynomial jets of independent atoms -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z Ω : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  {T : Set Atom} {U : Set X} {f : X → Y} {g : Ω → Z}
  (L : Lift T U f) {p : Ω →L[ℝ] X}

namespace Lift

abbrev E (Ω : Type) := Ω × L.V.X
abbrev N (Z : Type) := Z × L.R.X × X
def args : L.E Ω →L[ℝ] L.a.A.X := L.q.comp (ContinuousLinearMap.snd ℝ _ _)
def graph (p : Ω →L[ℝ] X) (z : Ω) : L.E Ω := (z,L.up (p z))

theorem release (ho : IsOpen U) (hg : JetPoly f p g) :
    ∃ H : L.E Ω → L.N Z, JetPoly L.a.f L.args H ∧
      (∀ z, p z ∈ U → H (L.graph p z) = (g z,0,0)) ∧
      ∀ z, p z ∈ U → ∀ᶠ w in 𝓝 (L.graph p z), H w = 0 → g w.1 = 0 ∧ w = L.graph p w.1 := by
  obtain ⟨F,hF,hf⟩ := L.poly_F
  obtain ⟨K,hK,hk⟩ := (L.differential ho).release hF (fun _ hx => (hf (L.inside hx)).trans (L.output _ hx)) hg
  let i := ContinuousLinearMap.fst ℝ Ω L.V.X
  let j := ContinuousLinearMap.snd ℝ Ω L.V.X
  obtain ⟨R,hR,hr⟩ := L.poly_r.pull j
  have ha : JetPoly L.a.f L.args (fun w => L.back (j w)-p (i w)) :=
    (JetPoly.linear (L.back.comp j) .var).sub (JetPoly.linear (p.comp i) .var)
  let H : L.E Ω → L.N Z := fun w => (K w,R w,L.back (j w)-p (i w))
  have he (z : Ω) (hz : p z ∈ U) : H (L.graph p z) = (g z,0,0) :=
    Prod.ext (hk _ hz) (Prod.ext ((hr (L.inside hz)).trans (L.zero _ hz)) (sub_eq_zero.mpr (L.section' _ hz)))
  refine ⟨H,hK.pair (hR.pair ha),he,fun z hz => ?_⟩
  have ht : ∀ᶠ w in 𝓝 (L.graph p z), L.args w ∈ L.a.box :=
    L.args.continuous.continuousAt.eventually (L.a.openBox.mem_nhds (L.inside hz))
  have hu : ∀ᶠ w in 𝓝 (L.graph p z), p w.1 ∈ U := (p.comp i).continuous.continuousAt.eventually (ho.mem_nhds hz)
  filter_upwards [ht,hu,j.continuous.continuousAt.eventually (L.unique _ hz)] with w ht hu hM h
  have h₁ : R w = 0 := congrArg (fun x => x.2.1) h
  have h₂ : L.back (j w) = p w.1 := sub_eq_zero.mp (congrArg (fun x => x.2.2) h)
  have hw : w = L.graph p w.1 := Prod.ext rfl ((hM ((hr ht).symm.trans h₁)).trans (congrArg L.up h₂))
  rw [hw,he _ hu] at h
  exact ⟨congrArg Prod.fst h,hw⟩

end Lift

theorem Atom.extends_sequence (a : Atom) {s : ℕ → a.A.X} {v : a.A.X} (h : ∀ i, s i ∈ a.box)
    (hv : Tendsto s atTop (𝓝 v)) : ExtendsAt a.f a.box v :=
  ⟨a.f,a.extension _ (mem_closure_of_tendsto hv (.of_forall h)),.of_forall fun _ _ => rfl⟩

/-- Every independent argument belongs to the given atomic list.
The equations themselves are polynomials in jets. -/
structure Tested (T : Set Atom) (g : Ω → Z) (z : ℕ → Ω) where
  a : Atom
  permit : Allowed T a
  V : FiniteSpace
  W : FiniteSpace
  test : Continuation.Enlargement g z V.X W.X a.A.X a.B.X W.X
  inside : ∀ i, test.args (test.points i) ∈ a.box
  equations : JetPoly a.f test.args test.eqn

include L in
theorem Lift.tested (ho : IsOpen U) {W : Set Ω} (hw : IsOpen W)
    (hm : MapsTo p W U) (hg : RationalJet f p W g) (z : ℕ → Ω) (hz : ∀ i, z i ∈ W ∧ g (z i) = 0) :
    Nonempty (Tested T g z) := by
  obtain ⟨F,hF,he⟩ := hg.clear
  obtain ⟨H,hH,hK,hL⟩ := L.release ho hF
  let x := L.graph p ∘ z
  have hi (i) : L.args (x i) ∈ L.a.box := L.inside (hm (hz i).1)
  let D : Continuation.Enlargement g z (L.E Ω) (L.N Z) L.a.A.X L.a.B.X (L.N Z) := {
    subseq := id
    increasing := strictMono_id
    points := x
    proj := Prod.fst
    continuous _ := continuousAt_fst
    projects _ := rfl
    domain := L.args ⁻¹' L.a.box
    isOpen := L.a.openBox.preimage L.args.continuous
    eqn := H
    member := hi
    solves := fun i => by
      change H (L.graph p (z i)) = 0
      rw [hK _ (hm (hz i).1),(he _ (hz i).1).mp (hz i).2]
      rfl
    germ := fun i => by
      have hv : ∀ᶠ w in 𝓝 (x i), w.1 ∈ W := continuousAt_fst.eventually (hw.mem_nhds (hz i).1)
      filter_upwards [hL _ (hm (hz i).1),hv] with w h hv he'
      obtain ⟨h₁,h₂⟩ := h he'
      exact ⟨(he _ hv).mpr h₁,fun h => h₂.trans (congrArg (L.graph p) h)⟩
    args := L.args
    box := L.a.box
    openBox := L.a.openBox
    inBox := fun _ h => h
    leaves := L.a.f
    initial := H
    jets := hH.rational
    formula := .stop (JetPoly.leaf .base).rational
    extensions := fun φ _ _ h => L.a.extends_sequence (fun i => hi (φ i)) h }
  exact ⟨⟨L.a,L.permit,space (L.E Ω),space (L.N Z),D,hi,hH⟩⟩

end Hilbert16.Interior.Bridge
