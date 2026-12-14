module

public import Hilbert16.Elimination.Simple

@[expose] public section

/-!
# Structural decisions in negligible mode (§8.77)

A tree records one finite sequence of decisions *before*
choosing a realization of the numerical floor or a Taylor
accuracy. Its existence does not by itself give error bounds
for re-expanding the tree.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination.Language
open Box
variable (P : Language)

inductive Skeleton : (B : Chart) → B.Scalar → HitFloor → Prop
  | sub {B : Chart} {F : B.Scalar} {L : HitFloor} (σ : ℕ → ℕ) (hs : StrictMono σ)
      (tail : Skeleton (B.sub σ hs) F (L.pull hs.tendsto_atTop)) : Skeleton B F L
  | identity {B : Chart} {F : B.Scalar} {L : HitFloor} (he : B.box.Identical F) : Skeleton B F L
  | small {B : Chart} {F : B.Scalar} {L : HitFloor} (H : B.W.First F) (hd : P.normal B (B.W.normalize H.order F))
      (hm : L.Negligible (B.values (B.W.monomial H.order))) : Skeleton B F L
  | divide {B : Chart} {F : B.Scalar} {L : HitFloor} (H : B.W.First F) (ho : 0 ≤ H.order)
      (hm : L.Visible (B.values (B.W.monomial H.order)))
      (tail : Skeleton B (B.W.normalize H.order F) L) : Skeleton B F L
  | simple {B : Chart} {F : B.Scalar} {L : HitFloor} (hn : P.normal B F) (A : B.box.Axis) (C : A.Simple F)
      (hh : L.Negligible (B.values F)) : Skeleton B F L
  | coarse {B : Chart} {F : B.Scalar} {L : HitFloor} {A m} (S : Site B F A m) (hs : P.site S)
      (hw : L.Negligible S.w) (hm : L.Negligible S.mass)
      (tail : Skeleton S.lower S.C.H L) : Skeleton B F L
  | rescale {B : Chart} {F : B.Scalar} {L : HitFloor} {A m} (S : Site B F A m) (hs : P.site S) (T : P.Rescaling S)
      (hm : L.Visible S.mass) (tail : Skeleton T.D T.R.field (T.next L)) : Skeleton B F L

def Ends (B : Chart) (F : B.Scalar) (L : HitFloor) : Prop :=
  (L.Visible (B.values F) → P.records.Returns B F) ∧
  (L.Negligible (B.values F) → P.Skeleton B F L)

/-- Construction requirements for the induction. In particular
the last condition requires a genuine promotion from a *lower*
negligible tree. Its proof must supply the re-expansion bounds
needed by the promotion. -/
structure Constructions : Prop where
  first : ∀ B F, P.eligible B F → B.box.Identical F ∨
    ∃ H : B.W.First F, 0 ≤ H.order ∧ P.normal B (B.W.normalize H.order F) ∧
      B.W.Differentiated (B.W.normalize H.order F)
  normal_sub : ∀ B F, P.normal B F → ∀ σ hs, P.normal (B.sub σ hs) F
  simple : ∀ B F, P.normal B F → ∀ (A : B.box.Axis), (∃ g, B.box.Limits F g ∧ A.Order g 1) →
    (∀ᶠ i in atTop, B.values F i ≠ 0) → Tendsto (B.values F) atTop (𝓝 0) →
    ∃ C : A.Simple F, Nonempty (P.SimpleLift C)
  site : ∀ B F, P.normal B F → ∀ (A : B.box.Axis) m, Nonempty (A.Contacts F m) →
    ∃ S : Site B F A m, P.site S
  site_sub : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ σ hs, P.site (S.sub σ hs)
  mass : ∀ {B F A m} (S : Site B F A m), P.site S → P.eligible S.lower S.C.H
  restrict : ∀ {B F A m} (S : Site B F A m), P.site S →
    (∀ i, S.w i = 0) → P.eligible S.lower (Axis.restrict S.C)
  expanded : ∀ {B F A m} (S : Site B F A m), P.site S →
    (∃ L : HitFloor, L.Visible S.mass) → ∀ (D : Chart) (R : A.rest.Change D.box), P.records.Valid S.lower D R S.C.H →
    ∀ a, D.Unit (S.C.H ∘ R.map) a → D.W.Asymptotic (D.W.normalize a (S.C.H ∘ R.map))
  bounded : ∀ {B F A m} (S : Site B F A m), P.site S → (∃ L : HitFloor, L.Visible S.mass) → ∀ I : P.Image S,
    Nonempty I.chart.BoundedLift → Nonempty (P.Rescaling S)
  escape : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Visible S.mass → ∀ I : P.Image S, I.chart.Escapes → Nonempty (P.Promotion S)
  realize : ∀ {B F A m} (S : Site B F A m), P.site S → ∀ (L : HitFloor) (hw : L.Visible S.w),
    (S.floor hw).Negligible S.mass → P.Skeleton S.lower S.C.H (S.floor hw) →
    Nonempty (P.Promotion S)

variable {P} {B : Chart} {F : B.Scalar} {L : HitFloor}

theorem Ends.of_sub {σ : ℕ → ℕ} {hs : StrictMono σ}
    (h : P.Ends (B.sub σ hs) F (L.pull hs.tendsto_atTop)) : P.Ends B F L :=
  ⟨fun hv => (h.1 (hv.pull hs.tendsto_atTop)).of_sub,
   fun hn => .sub σ hs (h.2 (hn.pull hs.tendsto_atTop))⟩

theorem ends_of_identical (h : B.box.Identical F) : P.Ends B F L := by
  refine ⟨fun hv => ?_,fun _ => .identity h⟩
  obtain ⟨_,hz,hn⟩ := (h.and hv.nonzero).exists
  exact (hn hz.self_of_nhds).elim

theorem ends_of_stable (h : B.box.Stable F) : P.Ends B F L :=
  ⟨fun _ => Records.returns_of_unit (Chart.monomial_of_stable h),
   fun hn => ((h.visible L).not_negligible hn).elim⟩

variable {A : B.box.Axis} {m : ℕ} {S : Site B F A m}

theorem Constructions.image (K : P.Constructions) (h : P.site S) (hv : ∃ L : HitFloor, L.Visible S.mass)
    (hr : P.records.Returns S.lower S.C.H) :
    Nonempty (P.Image S) := by
  obtain ⟨D,R,hk,hm⟩ := hr
  obtain ⟨I,hi,hf,hw⟩ := Chart.image R hm (K.expanded S h hv D R hk)
  exact ⟨⟨D,R,hk,I,hi,hf,hw⟩⟩

theorem Rescaling.ends (T : P.Rescaling S) (hs : P.site S) (hm : L.Visible S.mass)
    (ht : P.Ends T.D T.R.field (T.next L)) : P.Ends B F L :=
  ⟨fun hv => T.returns (ht.1 (T.visible hv)),
    fun hn => .rescale S hs T hm (ht.2 (T.negligible hn hm))⟩

end Hilbert16.Elimination.Language
