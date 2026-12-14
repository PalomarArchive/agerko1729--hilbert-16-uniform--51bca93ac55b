module

public import Hilbert16.Elimination.Skeleton

@[expose] public section

/-!
# Floor-mode branches (§§8.77, 8.89)

A lower call is made only on the coefficient function.
A same-dimension call uses the fixed, already calibrated
lift. The scalar inequalities rule out both unbounded
promotion cases in negligible mode.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Language
open Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}
  {A : B.box.Axis} {m : ℕ} {S : Site B F A m}

namespace Constructions
variable (K : P.Constructions)
include K

theorem positioned (hs : P.site S) (hp : S.Position L)
    (lower : ∀ δ, P.Ends S.lower S.C.H δ)
    (smaller : ∀ T : P.Rescaling S, P.Ends T.D T.R.field (T.next L)) : P.Ends B F L := by
  cases hp with
  | coarse hw hm =>
    exact ⟨fun hv => (hv.not_negligible (S.coarse_negligible hw hm)).elim,
      fun _ => .coarse S hs hw hm ((lower L).2 hm)⟩
  | narrow hw hm =>
    have h := (lower (S.floor hw)).2 hm
    obtain ⟨T⟩ := K.realize S hs L hw hm h
    exact ⟨fun _ => T.returns,fun hn => ((S.narrow_visible hw hm).not_negligible hn).elim⟩
  | wide hm control =>
    obtain ⟨I⟩ := K.image hs ⟨L,hm⟩ ((lower L).1 hm)
    rcases I.chart.alternatives with hb | ht
    · obtain ⟨T⟩ := K.bounded S hs ⟨L,hm⟩ I hb
      exact T.ends hs hm (smaller T)
    rcases control with hw | ⟨hw,hh⟩
    · exact ((ht.height_visible hm).not_negligible (hw.pull I.chart.inc.tendsto_atTop)).elim
    obtain ⟨T⟩ := K.escape S hs L hw hh I ht
    exact ⟨fun _ => T.returns,fun hn =>
      ((ht.field_visible hm).not_negligible (hn.pull I.chart.inc.tendsto_atTop)).elim⟩

theorem regular (hn : P.normal B F) {g : B.box.Y → ℝ} (hl : B.box.Limits F g) (ho : A.Order g 1)
    (hz : Tendsto (B.values F) atTop (𝓝 0)) : P.Ends B F L := by
  refine ⟨fun hv => ?_,fun h => .simple hn A (ho.simple hl).some h⟩
  obtain ⟨C,⟨T⟩⟩ := K.simple B F hn A ⟨g,hl,ho⟩ hv.nonzero hz
  exact T.returns

end Constructions

theorem ends_of_first (H : B.W.First F) (ha : 0 ≤ H.order)
    (hn : P.normal B (B.W.normalize H.order F))
    (he : L.Visible (B.values (B.W.monomial H.order)) ∨ L.Negligible (B.values (B.W.monomial H.order)))
    (h : P.Ends B (B.W.normalize H.order F) L) : P.Ends B F L := by
  let a := B.W.monomial H.order
  let G := B.W.normalize H.order F
  have heq : ∀ᶠ i in atTop, B.values F i = B.values a i * B.values G i :=
    Eventually.of_forall fun _ => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm
  refine ⟨fun hv => ?_,fun hh => ?_⟩
  · exact (h.1 (hv.factor (Records.monomial_moderate ha L) heq)).normalize ha
  rcases he with he | he
  · exact .divide H ha he (h.2 (hh.factor he heq))
  exact .small H hn he

abbrev reindex (H : B.W.First F) (σ : ℕ → ℕ) (hs : StrictMono σ) : (B.sub σ hs).W.First F :=
  ⟨H.order,H.coeff,H.analytic,H.nonzero,H.limit⟩

theorem Constructions.leading (K : P.Constructions) (H : B.W.First F)
    (ha : 0 ≤ H.order) (hn : P.normal B (B.W.normalize H.order F))
    (hd : B.W.Differentiated (B.W.normalize H.order F))
    (next : ∀ (D : Chart), D.box.dim ≤ B.box.dim → ∀ G, P.normal D G →
      ∀ g, D.box.Limits G g → ¬ g =ᶠ[𝓝 D.box.b] 0 → ∀ δ, P.Ends D G δ) : P.Ends B F L := by
  obtain ⟨σ,hs,he⟩ := L.classify (B.values (B.W.monomial H.order))
  let T := reindex H σ hs
  have hn' := K.normal_sub _ _ hn σ hs
  have ht := hd.limits H.analytic H.limit
  have ht' : (B.sub σ hs).box.Limits ((B.sub σ hs).W.normalize T.order F) T.coeff :=
    ⟨ht.analytic,ht.ordinary,ht.jets⟩
  apply Ends.of_sub (σ := σ) (hs := hs)
  exact ends_of_first T ha hn' he (next (B.sub σ hs) le_rfl _ hn' _ ht' T.nonzero _)

end Hilbert16.Elimination.Language
