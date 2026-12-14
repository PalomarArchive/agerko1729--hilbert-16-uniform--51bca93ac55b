module

public import Hilbert16.Insertion.Plan.Finish

@[expose] public section

/-! Preserve terminal suppression through a regular rescaling. -/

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

namespace Finishes
variable (hb hs) (d : K.Differential) (r : K.WidthRules) (a : K.Parameters)
include hb hs d r a

theorem change (R : X.box.Change Y.box) (hc : Conditioned R L)
    (p : Program K X L {F} Y {H} R.σ R.map)
    (he : ∀ᶠ z in onSlices Y.box,|F (R.map z)| ≤ |H z|)
    (ht : Finishes B S Y H (L.pull R.inc.tendsto_atTop)) : Finishes B S X F L := by
  intro u s b hu ho hr
  obtain ⟨v,t,hw,hv,ho',⟨i⟩⟩ := p.ordered hb hs d r a hu ho
  have hreg := i.regular b hb hs hr hc (L.pull R.inc.tendsto_atTop).visible_r
  obtain ⟨q⟩ := ht v t _ hv ho' hreg
  obtain ⟨hnear,haddr⟩ := hw.projects
  have hm : v.address ∘ Y.box.atHit =ᶠ[atTop] u.address ∘ X.box.atHit ∘ R.σ := by
    filter_upwards [Y.box.hits.eventually (haddr.filter_mono Y.box.ranges_le_nearby),R.hit] with j h₁ h₂
    exact h₁.trans (congrArg u.address h₂)
  refine ⟨q.prepend (hi:=R.inc) hc.goes (change_slices R) hnear haddr (p.pull r a) (.of_eq hm) (hw.widths r) ?_⟩
  apply q.stop.dominate (M:=1) (q.pull _ (p.pull r a _ (hu.available F rfl)))
  exact (q.sliced.eventually he).mono fun _ h => h.trans_eq (one_mul _).symm

theorem sub (σ : ℕ → ℕ) (hi : StrictMono σ)
    (ht : Finishes B S (X.sub σ hi) F (L.pull hi.tendsto_atTop)) : Finishes B S X F L :=
  change (X:=X) (Y:=X.sub σ hi) (F:=F) (H:=F) hb hs d r a (Change.subseq X.box σ hi) (.subseq X.box σ hi L)
    (.sub X L {F} σ hi) (.of_forall fun _ => le_rfl) ht

theorem divide (H : X.chart.W.First F) (ho : 0 ≤ H.order)
    (hm : L.Visible (X.chart.values (X.chart.W.monomial H.order)))
    (ht : Finishes B S X (X.chart.W.normalize H.order F) L) : Finishes B S X F L := by
  have hf : Calculated X.chart L {F} F := .input rfl
  have hp : Program K X L {F} X {X.chart.W.normalize H.order F} id id :=
    .evaluate _ _ _ _ (by rintro _ rfl; exact hf.normalize ho hm)
  refine change (X:=X) (Y:=X) hb hs d r a (Change.same X.box) (.subseq X.box id strictMono_id L) hp ?_ ht
  have hz : ∀ᶠ z in X.box.ranges,X.chart.W.monomial H.order z ≤ 1 := by
    rcases ho.eq_or_lt with he|he
    · rw [← he,X.chart.W.one]
      exact .of_forall fun _ => le_rfl
    exact (X.chart.W.small he _).eventually_le_const one_pos
  filter_upwards [hz.filter_mono (onSlices_le _)] with z hz
  change |F z| ≤ |F z / X.chart.W.monomial H.order z|
  rw [abs_div,abs_of_pos (X.chart.W.pos _ _),le_div_iff₀ (X.chart.W.pos _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) hz

theorem rescale {A : X.box.Axis} {m : ℕ} (C : X.Centre F A m) (T : C.Scale) (hm : L.Visible C.site.mass)
    (ht : Finishes B S T.Y T.R.field (T.data.next L)) : Finishes B S X F L := by
  obtain ⟨hc,hp⟩ := T.record L (.inl hm)
  refine change (X:=X) (Y:=T.Y) (L:=L) hb hs d r a T.range.change hc.1 hp ?_ ht
  change ∀ᶠ z in T.Y.box.slices,|F (T.R.project (T.Y.box.slice z))| ≤ |T.R.field (T.Y.box.slice z)|
  have hz := (External.slice_small T.mono T.small).abs
  rw [abs_zero] at hz
  filter_upwards [Axis.Calibrated.factor T.mono,hz.eventually_le_const one_pos] with z he hu
  change T.R.width _ ^ m * T.R.field _ = F (T.R.project _) at he
  rw [← he,abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)

end Finishes
end View
end Hilbert16.Insertion
