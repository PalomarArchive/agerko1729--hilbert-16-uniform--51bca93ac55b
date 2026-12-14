module

public import Hilbert16.Flags.ThickInterior

@[expose] public section

/-! Horizontal segments with constant ordinary and auxiliary
coordinates admit the same interior tests as the original chart. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Elimination.Scales
open Flags
variable {B : Box} {n : ℕ} (D : Scales B (n+1)) {a : Exponent (n+1)}

lemma outgrows_last (h : a < 0) (y : B.Y) : Tendsto (D.monomial a / D.Z (Fin.last n)) (B.free ×ˢ 𝓝 y) atTop := by
  let j := Fin.last n
  obtain ⟨i,hi,hp⟩ := neg_pos.mpr h
  change 0 < ofLex (-a) i at hp
  have hs (k : Fin (n+1)) (hk : k ≠ i) (hn : ofLex (-a) k ≠ 0) : D.Z k =o[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases lt_or_gt_of_ne hk with he | he
    · exact (hn (hi k he).symm).elim
    exact D.separated y i k he
  have hj : D.Z j =O[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases (Fin.le_last i).eq_or_lt with he|he
    · rw [he]
    exact (D.separated y i j he).isBigO
  have hz := D.grows y j
  have hl := ((log_littleO hz).trans_isBigO hj).neg_left
  have ht := grows_of_remainder (D.grows y i) hp (dominant_sum hl hs)
  change Tendsto (D.charge (-a) + (-log (D.Z j))) _ _ at ht
  rw [charge_neg] at ht
  refine (Real.tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [hz.eventually_gt_atTop 0] with w hw
  change Real.exp (-D.charge a w + -Real.log (D.Z j w)) = _
  rw [← sub_eq_add_neg,Real.exp_sub,Real.exp_log hw]
  rfl

end Hilbert16.Elimination.Scales

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

def horizontal (v : B.X) (w : B.X × B.Y) (t : ℝ) := (w.1 + t • v,w.2)
def span (v : B.X) (w : (B.X × B.Y) × ℝ) : Space D.f := (G.free (w.1.1 + w.2 • v),G.state w.1)
def spanPoint (v : B.X) (w : (B.X × B.Y) × ℝ) := D.sensed id (G.span v w,incline B.Y w.1.2)
def alongFree (B : Box) (y : B.Y) := (B.free ×ˢ 𝓝 y) ×ˢ 𝓝 (0:ℝ)

lemma span_drift (v : B.X) (y : B.Y) : Tendsto (Prod.fst ∘ G.span v) (alongFree B y) D.box.drift := by
  have hs : Tendsto (fun t : ℝ => t • G.free v) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).smul_const (G.free v))
  have ht : Tendsto (fun w : (B.X × B.Y) × ℝ => G.free w.1.1) (alongFree B y) D.box.free :=
    G.inputs.comp (tendsto_fst.comp tendsto_fst)
  exact (System.add_drift ht (hs.comp tendsto_snd)).congr' (.of_forall fun _ => by simp [span])

lemma span_snd (v : B.X) {y : B.Y} (m : Ultrafilter ((B.X × B.Y) × ℝ)) (hm : (m : Filter _) ≤ alongFree B y) :
    ∃ c, Tendsto (G.span v) (m : Filter _) (D.box.drift ×ˢ 𝓝 c) := by
  obtain ⟨K,hK,hb⟩ := G.bounded y
  have ht : K ∈ m.map (Prod.snd ∘ G.span v) := hm (tendsto_fst.eventually hb)
  obtain ⟨c,_,hc⟩ := hK.ultrafilter_le_nhds' _ ht
  exact ⟨c,((G.span_drift v y).mono_left hm).prodMk hc⟩

lemma span_growth (v : B.X) (y : B.Y) {e : Exponent (D.n+1)} (he : e < 0) :
    Tendsto ((D.W.monomial e / D.W.Z (Fin.last D.n)) ∘ G.span v) (alongFree B y) atTop := by
  rw [Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨c,hc⟩ := G.span_snd v m hm
  exact (D.thickScales.outgrows_last he c).comp hc

variable {G} (h : G.Linked bg)
include h

theorem Linked.span_interior (v : B.X) :
    ∀ᶠ y in 𝓝 B.b, Tendsto (G.spanPoint v) (alongFree B y) (D.M.interiorFilter bg (incline B.Y y)) := by
  filter_upwards [Box.ordinary_near (h.agrees.filter_mono B.ranges_le_nearby)] with y he
  rw [Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  obtain ⟨c,hc⟩ := G.span_snd v m hm
  have ht : Tendsto Prod.fst (m : Filter ((B.X × B.Y) × ℝ)) (B.free ×ˢ 𝓝 y) := (show Tendsto Prod.fst (alongFree B y) _ from tendsto_fst).mono_left hm
  exact System.thick_interior G.total hc (((incline B.Y).continuous.tendsto y).comp (tendsto_snd.comp ht)) (ht.eventually he)

end Hilbert16.Insertion.StateGraph


