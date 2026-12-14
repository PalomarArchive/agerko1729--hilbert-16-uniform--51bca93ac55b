module

public import Hilbert16.Flags.FreeSpan

@[expose] public section

/-! The free input filter enlarged by independent shifts converging
to zero. Every local germ test is dominated by this filter. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

def blur := map (fun w : B.X × B.X => w.1+w.2) (B.free ×ˢ 𝓝 0)
def blurred := B.blur ×ˢ 𝓝 B.b

lemma blur_shift {α : Type} {l : Filter α} {x h : α → B.X} (hx : Tendsto x l B.free)
    (hh : Tendsto h l (𝓝 0)) : Tendsto (x+h) l B.blur :=
  tendsto_map.comp (hx.prodMk hh)

lemma free_le_blur : B.free ≤ B.blur := by
  have h := B.blur_shift tendsto_id (tendsto_const_nhds (x:=(0:B.X)))
  exact tendsto_id'.mp (h.congr' (.of_forall fun _ => add_zero _))

lemma ranges_le_blurred : B.ranges ≤ B.blurred := prod_mono B.free_le_blur le_rfl

lemma nearby_le_blurred : B.nearby ≤ B.blurred := by
  intro s hs
  obtain ⟨X,hX,Y,hY,ht⟩ := mem_prod_iff.mp hs
  obtain ⟨Z,hZ,V,hV,h⟩ := mem_prod_iff.mp hX
  refine eventually_bind.mpr ?_
  filter_upwards [tendsto_fst.eventually hZ,tendsto_snd.eventually (eventually_eventually_nhds.mpr hY)] with q hz hy
  have he : Tendsto (fun w : B.X × B.Y => w.1-q.1) (𝓝 q) (𝓝 0) := by
    simpa only [sub_self] using ((continuous_fst.tendsto q).sub_const q.1)
  filter_upwards [he.eventually hV,(continuous_snd.tendsto q).eventually hy] with w hw hu
  refine ht ⟨?_,hu⟩
  have hf : q.1+(w.1-q.1) ∈ X := h (a:=(q.1,w.1-q.1)) ⟨hz,hw⟩
  rwa [add_sub_cancel] at hf

lemma blur_near {s : Set (B.X × B.Y)} (h : s ∈ B.blurred) :
    ∀ᶠ y in 𝓝 B.b,s ∈ B.blur ×ˢ 𝓝 y := by
  obtain ⟨X,hX,Y,hY,hs⟩ := mem_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr hY).mono fun _ h => mem_prod_iff.mpr ⟨X,hX,Y,h,hs⟩

end Hilbert16.Elimination.Box

namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α X Y : Type} {B : Box} {D : System α} (G : StateGraph D B)

lemma terminal_point (ξ : X → Y) (τ : B.X × B.Y → X) (w) :
    (G.pointAt ξ τ w).1 0 = (G.W.Z (Fin.last D.n) w:ℂ) := by
  change (G.W.Z (Fin.rev 0) w:ℂ) = _
  rw [Fin.rev_zero]

lemma terminal_value (w : B.X × B.Y) :
    G.W.Z (Fin.last D.n) w = G.free w.1 (D.index D.M.zero_free) := by
  change D.node (Fin.last D.n).rev (G.push w) = _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  rfl

theorem free_blur : Tendsto G.free B.blur D.box.drift := by
  rw [Box.blur,tendsto_map'_iff]
  have ht : Tendsto (G.free ∘ Prod.fst) (B.free ×ˢ 𝓝 (0:B.X)) D.box.free := G.inputs.comp tendsto_fst
  have hu : Tendsto (G.free ∘ Prod.snd) (B.free ×ˢ 𝓝 (0:B.X)) (𝓝 0) := by
    simpa only [map_zero] using (G.free.continuous.tendsto 0).comp
      (show Tendsto Prod.snd (B.free ×ˢ 𝓝 (0:B.X)) _ from tendsto_snd)
  exact (System.add_drift ht hu).congr' (.of_forall fun _ => (map_add _ _ _).symm)

lemma terminal_blur (y : B.Y) : Tendsto (G.W.Z (Fin.last D.n)) (B.blur ×ˢ 𝓝 y) atTop := by
  have ht : Tendsto (fun w : B.X × B.Y => (G.free w.1,G.c)) (B.blur ×ˢ 𝓝 y) (D.box.drift ×ˢ 𝓝 G.c) :=
    (G.free_blur.comp tendsto_fst).prodMk tendsto_const_nhds
  refine ((D.thickScales.grows G.c (Fin.last D.n)).comp ht).congr' (.of_forall fun w => ?_)
  change D.node (Fin.last D.n).rev _ = _
  rw [Fin.rev_last,D.free_node D.M.zero_free,G.terminal_value]
  rfl

lemma horizontal_blur (v : B.X) (y : B.Y) :
    Tendsto (uncurry (horizontal v)) (alongFree B y) (B.blur ×ˢ 𝓝 y) := by
  have ht : Tendsto (fun w : (B.X × B.Y) × ℝ => w.2 • v) (alongFree B y) (𝓝 0) := by
    simpa only [zero_smul] using (show Tendsto Prod.snd (alongFree B y) (𝓝 (0:ℝ)) from tendsto_snd).smul_const v
  exact (B.blur_shift (tendsto_fst.comp tendsto_fst) ht).prodMk (tendsto_snd.comp tendsto_fst)

end Hilbert16.Insertion.StateGraph
