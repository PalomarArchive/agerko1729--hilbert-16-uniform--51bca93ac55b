module

public import Hilbert16.Flags.CoverInsertion

@[expose] public section

/-! Ambient neighborhoods commute with adjoining a convergent,
locally compact ordinary parameter. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination
open Flags

theorem nearby_append {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] {l : Filter X} {k : Filter Z} {y : Y} {g : X × Y → Z}
    (hg : Continuous g) (ht : Tendsto g (l ×ˢ 𝓝 y) k) :
    Tendsto g (l.bind 𝓝 ×ˢ 𝓝 y) (k.bind 𝓝) := by
  intro s hs
  have h : interior s ∈ k := (eventually_bind.mp hs).mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp (ht h)
  obtain ⟨K,hK,hc,hv⟩ := Layout.compact_refine hV
  let W := {x | ∀ t ∈ K, g (x,t) ∈ s}
  have hW : W ∈ l.bind 𝓝 := by
    apply eventually_bind.mpr
    filter_upwards [hU] with x hx
    have he : ∀ᶠ p in 𝓝 x ×ˢ 𝓝ˢ K, g p ∈ s := hc.mem_prod_nhdsSet_of_forall fun t ht => by
      rw [← nhds_prod_eq]
      exact hg.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (hUV (show (x,t) ∈ U ×ˢ V from ⟨hx,hv ht⟩)))
    exact eventually_prod_principal_iff.mp (he.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
  exact mem_prod_iff.mpr ⟨W,hW,K,hK,fun _ h => h.1 _ h.2⟩

lemma Box.Axis.put_nearby {B : Box} (A : B.Axis) :
    Tendsto A.put (A.rest.nearby ×ˢ 𝓝 A.t) B.nearby :=
  nearby_append (continuous_iff_continuousAt.mpr fun _ => (A.analytic _).continuousAt) A.put_limit

end Hilbert16.Elimination

namespace Hilbert16.Insertion.Parameter
open Flags Complexify Elimination
variable (P : Parameter) (B : Box)

def join (w : (B.X × B.Y) × ℝ) : (P.box B).X × (P.box B).Y := (w.1.1,w.1.2,w.2)
def split (w : (P.box B).X × (P.box B).Y) := (P.old B w,P.value B w)

theorem join_limit : Tendsto (P.join B) (B.ranges ×ˢ 𝓝 P.c) (P.box B).ranges :=
  (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)

theorem join_nearby : Tendsto (P.join B) (B.nearby ×ˢ 𝓝 P.c) (P.box B).nearby :=
  nearby_append ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (P.join_limit B)

theorem split_nearby : Tendsto (P.split B) (P.box B).nearby (B.nearby ×ˢ 𝓝 P.c) :=
  (Box.nearby_map (P.goes B) (.of_forall fun _ => (P.old B).continuous.continuousAt)).prodMk
    (Box.tendsto_nearby (P.values B) (.of_forall fun _ => (P.value B).continuous.continuousAt))

def complexJoin (w : ComplexSpace B.Y × ℂ) :=
  extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ) w.1 + w.2 • incline (P.box B).Y (0,1)

lemma analytic_complexJoin (w) : AnalyticAt ℂ (P.complexJoin B) w :=
  (((extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ)).analyticAt _).comp analyticAt_fst).add
    (analyticAt_snd.smul analyticAt_const)

lemma complexJoin_eq (y : B.Y) (t : ℝ) :
    P.complexJoin B (incline B.Y y,t) = incline (P.box B).Y (y,t) := by
  unfold complexJoin
  rw [extendArrow_eq]
  change incline (P.box B).Y (y,0) + t • incline (P.box B).Y (0,1) = _
  rw [← map_smul,← map_add]
  simp

lemma complexJoin_fst (w) :
    extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ) (P.complexJoin B w) = w.1 := by
  have ht : ∀ z : ComplexSpace B.Y, extendArrow (ContinuousLinearMap.fst ℝ B.Y ℝ)
      (extendArrow (ContinuousLinearMap.inl ℝ B.Y ℝ) z) = z := by
    intro z
    rw [← line_I B.Y z,line]
    simp only [map_add,map_smul,extendArrow_eq]
    rfl
  simp [complexJoin,ht,extendArrow_eq]

end Hilbert16.Insertion.Parameter

