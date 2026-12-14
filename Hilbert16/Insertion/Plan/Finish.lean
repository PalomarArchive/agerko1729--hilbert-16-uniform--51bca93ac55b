module

public import Hilbert16.Insertion.Plan.Restrict
public import Hilbert16.Insertion.Plan.Rescale
public import Hilbert16.Insertion.Plan.Sliced
public import Hilbert16.Insertion.OrderedProgram
public import Hilbert16.Insertion.WalkWidths

@[expose] public section

/-! A terminal regular system for a negligible equation, relative to its initial workspace. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}


variable {F : X.box.Scalar} {H : Y.box.Scalar} {s : u.Surface} {b : RowSplit s.E}

structure Finish (u : View B S X L U) (F : X.box.Scalar) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  Y : Vertex K
  terms : Y.fields
  v : View B S Y (L.pull inc.tendsto_atTop) terms
  s : v.Surface
  b : RowSplit s.E
  cert : v.Certified
  order : s.Ordered
  regular : s.Regular b
  g : Y.points → X.points
  goes : Tendsto g Y.box.ranges X.box.ranges
  sliced : Tendsto g (onSlices Y.box) (onSlices X.box)
  nearby : Tendsto g Y.box.nearby X.box.nearby
  agrees : v.address =ᶠ[Y.box.nearby] u.address ∘ g
  pull : ∀ f ∈ K.algebra X.chart,f ∘ g ∈ K.algebra Y.chart
  shift : Horizontal (L.pull inc.tendsto_atTop) (v.address ∘ Y.box.atHit) (u.address ∘ X.box.atHit ∘ σ)
  stop : Suppressed Y.chart (L.pull inc.tendsto_atTop) (F ∘ g)
  vWidths : u.Widths → v.Widths

namespace Finish

def done (h : u.Certified) (ho : s.Ordered) (hr : s.Regular b) (he : Suppressed X.chart L F) :
    u.Finish F :=
  ⟨id,strictMono_id,X,U,u,s,b,h,ho,hr,id,tendsto_id,tendsto_id,tendsto_id,.rfl,fun _ h => h,.of_eq .rfl,he,id⟩

variable {hi : StrictMono σ} {e : View B S Y (L.pull hi.tendsto_atTop) T}

def prepend (p : e.Finish H)
    (hg : Tendsto g Y.box.ranges X.box.ranges)
    (ht : Tendsto g (onSlices Y.box) (onSlices X.box))
    (hn : Tendsto g Y.box.nearby X.box.nearby)
    (ha : e.address =ᶠ[Y.box.nearby] u.address ∘ g)
    (hp : ∀ f ∈ K.algebra X.chart,f ∘ g ∈ K.algebra Y.chart)
    (hm : Horizontal (L.pull hi.tendsto_atTop) (e.address ∘ Y.box.atHit) (u.address ∘ X.box.atHit ∘ σ))
    (hw : u.Widths → e.Widths)
    (he : Suppressed p.Y.chart (L.pull (hi.comp p.inc).tendsto_atTop) (F ∘ g ∘ p.g)) :
    u.Finish F :=
  ⟨σ ∘ p.σ,hi.comp p.inc,p.Y,p.terms,p.v,p.s,p.b,p.cert,p.order,p.regular,
    g ∘ p.g,hg.comp p.goes,ht.comp p.sliced,hn.comp p.nearby,
    p.agrees.trans (p.nearby.eventually ha),fun _ h => p.pull _ (hp _ h),
    p.shift.trans (hm.pull p.inc.tendsto_atTop),he,fun h => p.vWidths (hw h)⟩

end Finish

def Finishes (B : Vertex K) (S : B.fields) (X : Vertex K) (F : X.box.Scalar) (L : HitFloor) :=
  ∀ (u : View B S X L {F}) (s : u.Surface) (b : RowSplit s.E),
    u.Certified → s.Ordered → s.Regular b → Nonempty (u.Finish F)

end View
end Hilbert16.Insertion
