module

public import Hilbert16.Insertion.Calculation

@[expose] public section

/-! The sequence of elementary coordinate operations returned by
a lower-dimensional call. The actual ambient system is retained
at every vertex so successive width slots can be composed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

structure Vertex (K : GraphRules) where
  α : Type
  system : System α
  box : Box
  graph : StateGraph system box
  good : K.good graph

namespace Vertex
variable {α : Type} {D : System α} {B : Box} {K : GraphRules} {G : StateGraph D B}

abbrev of (hg : K.good G) : Vertex K := ⟨α,D,B,G,hg⟩
abbrev chart (X : Vertex K) := X.graph.chart
abbrev points (X : Vertex K) := X.box.X × X.box.Y
abbrev fields (X : Vertex K) := Set X.box.Scalar
abbrev sub (X : Vertex K) (σ : ℕ → ℕ) (hs : StrictMono σ) :=
  of (K.subseq X.graph X.good σ hs).1

end Vertex

def pulled {X Y : Type} (S : Set (X → ℝ)) (g : Y → X) := (fun f => f ∘ g) '' S

inductive Program (K : GraphRules) : (X : Vertex K) → HitFloor → X.fields →
    (Y : Vertex K) → Y.fields → (ℕ → ℕ) → (Y.points → X.points) → Prop
  | evaluate (X : Vertex K) (L : HitFloor) (S T : X.fields)
      (h : ∀ f ∈ T, Calculated X.chart L S f) : Program K X L S X T id id
  | sub (X : Vertex K) (L : HitFloor) (S : X.fields) (σ : ℕ → ℕ) (hs : StrictMono σ) :
      Program K X L S (X.sub σ hs) S σ id
  | param (X : Vertex K) (L : HitFloor) (S : X.fields) (P : Parameter)
      (hp : K.good (P.graph X.graph)) :
      Program K X L S (Vertex.of hp) (pulled S (P.old X.box)) P.σ (P.old X.box)
  | slot (X : Vertex K) (L : HitFloor) (S : X.fields) {U : HitFloor} (P : GraphLift X.graph (clock U))
      (hp : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
      Program K X L S (Vertex.of hp) (insert P.liftWidth (pulled S P.old)) P.σ P.old
  | root (X : Vertex K) (L : HitFloor) (S : X.fields) {A : X.box.Axis} {f : X.box.Scalar}
      (hf : Calculated X.chart L S f) {t} (ht : A.RootGraph f t)
      (hit : ∀ᶠ i in atTop, A.plan t (A.rest.atHit i) = X.box.atHit i)
      {H : StateGraph X.system A.rest} (hh : K.good H)
      (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
      (pull : ∀ u ∈ K.algebra X.chart, u ∘ A.plan t ∈ K.algebra H.chart) :
      Program K X L S (Vertex.of hh) (pulled S (A.plan t)) id (A.plan t)
  | append {X Y Z : Vertex K} {S T U L σ τ g p} (hs : StrictMono σ)
      (h : Program K X L S Y T σ g) (k : Program K Y (L.pull hs.tendsto_atTop) T Z U τ p) :
      Program K X L S Z U (σ ∘ τ) (g ∘ p)
  | germ {X Y : Vertex K} {S T L σ g p}
      (h : Program K X L S Y T σ g) (he : g =ᶠ[Y.box.nearby] p) : Program K X L S Y T σ p

end Hilbert16.Insertion
