module

public import Hilbert16.Flags.Intrinsic.AxisRing
public import Hilbert16.Flags.Intrinsic.FolioStart

@[expose] public section

/-! A development gives holomorphy on the interior filter,
even without a finite central limit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y} {U : Tree n Y (n+1)}

theorem Development.root_analytic (h : L.Development bg J U) (hj : J ∈ 𝓝 y) :
    ∀ᶠ z in L.interiorFilter bg y,AnalyticAt ℂ U.root z := by
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A hA β m _ B V p T ord K hi
  have ht := (hA T hi).hol
  rw [T.delay_points] at ht
  exact ht.filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (C : Collection (D:=D) bg)
  {F : B.X × B.Y → ℂ} {s : Filter (Point D.n (ComplexSpace B.Y))}
  (hg : G.Linked bg) (hs : s ≤ D.wide.interiorFilter bg (incline B.Y B.b))
include hg hs

theorem Collection.axis_cover (h : G.InitialValue bg F) : (start G bg C).AxisRead s F := by
  obtain ⟨U,J,hJ,⟨hu,k,A,hf⟩,he⟩ := h.jetted hg
  obtain ⟨M,hM⟩ := D.wide.exists_fixed
  let E := max M A
  have hc : D.wide.FreezeContext E (realCoords B.Y B.b) bg := ⟨hM.widen (le_max_left ..),hg.analytic,hg.symmetric⟩
  have ht := (D.wide_rule.symm.target_tree hc hJ hu hf (le_max_right M A)).register
  refine ⟨U,⟨⟨⟨J,hJ,?_⟩,(C.accepts E).mono fun _ h => h.checked ht.checked⟩,
    (hu.root_analytic hJ).filter_mono (hs.trans D.wide_rule.symm.interior_le)⟩,he⟩
  simpa only [start,image_id] using hu.legal

omit hg hs
structure AxisBasics (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ))) : Prop where
  ordinary : ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ (P.axisRing s).ring
  power : ∀ a,G.W.monomial a ∈ (P.axisRing s).ring

include hg hs
theorem Collection.axis_basics : (start G bg C).AxisBasics s :=
  ⟨fun h => C.axis_cover hg hs (.ordinary (G.W.regular_ordinary h)),
    fun a => C.axis_cover hg hs (.ordinary (G.W.regular_monomial a))⟩

end Hilbert16.Insertion.StateGraph.Folio
