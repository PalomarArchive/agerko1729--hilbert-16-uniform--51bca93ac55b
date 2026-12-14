module

public import Hilbert16.Insertion.ProgramScale
public import Hilbert16.Insertion.ProgramSimple

@[expose] public section

/-! In the negligible case keep every lower root, divided
equation and completed lift prior to selecting a new width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable {K : GraphRules}

inductive Plan (K : GraphRules) : (X : Vertex K) → X.box.Scalar → HitFloor → Prop
  | sub {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (σ : ℕ → ℕ) (hs : StrictMono σ)
      (tail : Plan K (X.sub σ hs) F (L.pull hs.tendsto_atTop)) : Plan K X F L
  | identity {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}
      (hf : F ∈ K.algebra X.chart) (he : F =ᶠ[X.box.nearby] 0) : Plan K X F L
  | small {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (H : X.chart.W.First F)
      (hd : X.chart.W.normalize H.order F ∈ K.algebra X.chart)
      (hm : L.Negligible (X.chart.values (X.chart.W.monomial H.order))) : Plan K X F L
  | divide {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (H : X.chart.W.First F) (ho : 0 ≤ H.order)
      (hm : L.Visible (X.chart.values (X.chart.W.monomial H.order)))
      (tail : Plan K X (X.chart.W.normalize H.order F) L) : Plan K X F L
  | simple {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} (hf : F ∈ K.algebra X.chart)
      (A : X.box.Axis) (C : A.Simple F) (hr : A.RootGraph F (ZeroGraph.central C))
      (hh : L.Negligible (X.chart.values F)) : Plan K X F L
  | coarse {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} {A m} (S : X.Centre F A m)
      (hw : L.Negligible S.site.w) (hm : L.Negligible S.site.mass)
      (tail : Plan K S.lower S.C.H L) : Plan K X F L
  | rescale {X : Vertex K} {F : X.box.Scalar} {L : HitFloor} {A m} (S : X.Centre F A m)
      (T : S.Scale) (hm : L.Visible S.site.mass)
      (tail : Plan K T.Y T.R.field (T.data.next L)) : Plan K X F L

variable {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}

theorem Plan.skeleton (h : Plan K X F L) : K.conditioned.Skeleton X.chart F L := by
  induction h with
  | sub σ hs _ ih => exact .sub σ hs ih
  | identity _ he => exact .identity (Box.identical_of_nearby he)
  | @small X F L H hd hm => exact .small H (.intro X.graph X.good hd) hm
  | divide H ho hm _ ih => exact .divide H ho hm ih
  | @simple X F L hf A C _ hh => exact .simple (.intro X.graph X.good hf) A C hh
  | coarse S hw hm _ ih => exact .coarse S.site S.placed hw hm ih
  | rescale S T hm _ ih => exact .rescale S.site S.placed T.data hm ih

def Ends (X : Vertex K) (F : X.box.Scalar) (L : HitFloor) :=
  (L.Visible (X.chart.values F) → Nonempty (X.Result F)) ∧
    (L.Negligible (X.chart.values F) → Plan K X F L)

theorem Ends.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ} (h : (X.sub σ hs).Ends F (L.pull hs.tendsto_atTop)) :
    X.Ends F L :=
  ⟨fun hv => ⟨(h.1 (hv.pull hs.tendsto_atTop)).some.of_sub⟩,
    fun hn => .sub σ hs (h.2 (hn.pull hs.tendsto_atTop))⟩

theorem ends_stable (h : X.box.Stable F) : X.Ends F L :=
  ⟨fun _ => ⟨Result.stable (Chart.monomial_of_stable h)⟩,fun hn => ((h.visible L).not_negligible hn).elim⟩

theorem ends_identical (hf : F ∈ K.algebra X.chart) (he : F =ᶠ[X.box.nearby] 0) : X.Ends F L := by
  refine ⟨fun hv => ?_,fun _ => .identity hf he⟩
  obtain ⟨_,hh,hn⟩ := ((X.box.hits.eventually (he.filter_mono X.box.ranges_le_nearby)).and hv.nonzero).exists
  exact (hn hh).elim

end Hilbert16.Insertion.Vertex
