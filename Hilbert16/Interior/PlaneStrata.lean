module

public import Hilbert16.Interior.PersistentCover
public import Hilbert16.Interior.Mask
public import Hilbert16.Interior.PlaneRank

@[expose] public section

/-!
# Uniform geometric stratification of compactly presented planar images

Classify a cover of those image points outside the fibre interior.
There is no regularity requirement on the original equations, and
the auxiliary variables can have arbitrary finite dimension.
-/

noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open RegularCover GlobalGraph PlaneTests TangentDirections Projection

variable {α P X Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Datum P X Z} {u w : P × X → Plane} {K : Set (P × X)}
  {p : α → P} {V : α → Plane → Plane}

def agrees (a b : Plane) := ∃ t : ℝ, t ≠ 0 ∧ a = t • b

structure EdgeData (D : Datum P X Z) (u w : P × X → Plane) (K : Set (P × X))
    (p : α → P) (V : α → Plane → Plane) : Prop where
  data : CompactData D u K
  analytic : AnalyticOnNhd ℝ w K
  velocity : ∀ a x, x ∈ D.fibre (p a) → agrees (w (p a,x)) (V a (u (p a,x)))


def edge (D : Datum P X Z) (u : P × X → Plane) (p : P) :=
  {x ∈ D.fibre p | u (p,x) ∉ interior (slice u p '' D.fibre p)}

namespace EdgeData

variable (h : EdgeData D u w K p V) {F : P × X → Y}

include h in
theorem masked (hF : AnalyticOnNhd ℝ F K) (B : Y →L[ℝ] X) (k : Finset (Option Label)) :
    let t := PlaneTests.fullTest F u w B
    let d := Mask.margin (minor F B) t k
    let f := Mask.eqn D.f t k
    (cover p u V).good (persistent (fun a => {x ∈ edge D u a | 0 < d (a,x)}) F f) := by
  classical
  let t := PlaneTests.fullTest F u w B
  let d := Mask.margin (minor F B) t k
  let f := Mask.eqn D.f t k
  have ht (z) (hz : z ∈ K) (i) : AnalyticAt ℝ (t i) z :=
    PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) i
  have hd : AnalyticOnNhd ℝ d K := fun z hz => Mask.analytic_margin (analytic_minor (hF z hz)) (ht z hz)
  have hf : AnalyticOnNhd ℝ f K := fun z hz => Mask.analytic_eqn (h.data.eqn z hz) (ht z hz)
  let U := D.dom.restrict d (hd.mono h.data.inside)
  have hU : U.U ⊆ K := fun _ hz => h.data.inside hz.1
  let G : Datum P X Y := ⟨U,F,hF.mono hU⟩
  have hG : G.FullRank := by
    intro p x hx y
    have he := (Mask.positive.mp hx.1.2).1
    obtain ⟨u,hu⟩ := ((determinant_ne_zero _).mp he).2 y
    exact ⟨B u,hu⟩
  have hb : G.ComponentBound := by
    apply G.presentation_basic.bound_of_compact h.data.compact _ hU
    intro z hz
    exact (hF z hz).prod (analyticAt_pi_iff.mpr fun i => Fin.cases (hd z hz)
      (fun j => h.data.margins j z hz) i)
  let s := fun a => {x ∈ edge D u a | 0 < d (a,x)}
  have hs : ∀ p x, x ∈ s p → (p,x) ∈ G.dom.U := fun _ _ hx => ⟨hx.1.1.1,hx.2⟩
  refine regular_cover hb hG hs (hf.mono hU) ?_
  rintro a T hl hT h₀ ⟨z,hz,he⟩
  have hu (x) (hx : x ∈ T) : (p a,x) ∈ K := hU (hT hx).1
  have hp (x) (hx : x ∈ T) := Mask.positive.mp (hT hx).1.2
  have hq (x) (hx : x ∈ T) := Mask.zero.mp (h₀ _ hx)
  have hi : T ⊆ D.fibre (p a) := fun _ hx => ⟨(hT hx).1.1,(hq _ hx).1⟩
  have hnr : LowRank (slice F (p a)) (slice u (p a)) z := lowRank_at_edge hl
    (fun x hx => (h.data.analytic _ (hu x hx)).comp (analyticAt_const.prod analyticAt_id))
    hz (fun h' => he.1.2 (interior_mono (image_mono hi) h'))
  have hm (x) (hx : x ∈ T) : t none (p a,x) = 0 ↔ LowRank (slice F (p a)) (slice u (p a)) x :=
    fullTest_zero (hF _ (hu x hx)) (h.data.analytic _ (hu x hx))
  have hn : none ∉ k := fun h' => (hp z hz).2 none h' ((hm z hz).mpr hnr)
  have he : ∀ x ∈ T, LowRank (slice F (p a)) (slice u (p a)) x := fun x hx =>
    (hm x hx).mp ((hq x hx).2 none hn)
  refine PlaneTests.kind (F := F) (B := B) (w := w) hl (fun x hx => hF _ (hu x hx))
    (fun x hx => h.data.analytic _ (hu x hx)) (fun x hx => (hp x hx).1)
    (fun x hx => h.velocity _ _ (hi hx)) he ?_
  intro b
  by_cases hb : some b ∈ k
  · exact Or.inr fun x hx => (hp x hx).2 (some b) hb
  exact Or.inl fun x hx => (hq x hx).2 (some b) hb

include h in
theorem step (hF : AnalyticOnNhd ℝ F K) : Step (cover p u V) K (edge D u) F := by
  classical
  let A := MinorIndex X Y × Finset (Option Label)
  let b := fun i : A => columns i.1
  let t := fun i => PlaneTests.fullTest F u w (b i)
  let d := fun i => Mask.margin (minor F (b i)) (t i) i.2
  let f := fun i => Mask.eqn D.f (t i) i.2
  let s := fun i a => {x ∈ edge D u a | 0 < d i (a,x)}
  refine ⟨A,inferInstance,f,s,?_,?_,fun i => h.masked hF (b i) i.2⟩
  · exact fun i z hz => Mask.analytic_eqn (h.data.eqn z hz) (fun j =>
      PlaneTests.analytic_fullTest (hF z hz) (h.data.analytic z hz) (h.analytic z hz) j)
  intro r x hx
  obtain ⟨i,hi⟩ := exists_columns_bijective hx.2.2
  have hm : minor F (columns i) (r,x) ≠ 0 := (determinant_ne_zero _).mpr hi
  obtain ⟨k,hk,he⟩ := Mask.choose (f := PlaneTests.fullTest F u w (columns i)) hm hx.1.1.2
  exact ⟨(i,k),⟨hx.1,hk⟩,he⟩

include h in
theorem stratification : ∃ n, ∀ a, Classed (V a) (output D p u a \ interior (output D p u a)) n := by
  obtain ⟨n,hn⟩ := of_regular (cover p u V) h.data.compact (s := edge D u)
    (fun _ _ hx => h.data.inside hx.1.1) (fun _ _ _ _ _ hF => h.step hF)
  refine ⟨n,fun a => (hn a).mono ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,he⟩
  exact ⟨x,⟨hx,he⟩,rfl⟩

end EdgeData

structure ThinData (D : Datum P X Z) (u w : P × X → Plane) (K : Set (P × X))
    (p : α → P) (V : α → Plane → Plane) : Prop extends EdgeData D u w K p V where
  thin : ∀ a, interior (output D p u a) = ∅

theorem ThinData.stratification (h : ThinData D u w K p V) : ∃ n, ∀ a, Classed (V a) (output D p u a) n := by
  obtain ⟨n,hn⟩ := h.toEdgeData.stratification
  exact ⟨n,fun a => by simpa only [h.thin,sdiff_empty] using hn a⟩

end Hilbert16.Geometry
