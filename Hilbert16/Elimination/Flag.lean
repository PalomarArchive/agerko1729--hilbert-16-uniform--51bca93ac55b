module

public import Hilbert16.Elimination.Descent
public import Hilbert16.Flags.Existence
public import Hilbert16.Flags.Layout
public import Hilbert16.Flags.Promotion

@[expose] public section

/-!
# An initial elimination chart from a saturated flag (§14.24)

All ordinary directions of the ambient sequence are retained.
The product splitting is an isomorphism because the divergent
and convergent entries of a valid flag are disjoint.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} {f g : Frame (ι → ℝ)}
  {l : Filter (ι → ℝ)} {n : ℕ}

abbrev Free (g : Frame (ι → ℝ)) := ↥g.free → ℝ
abbrev Ordinary (g : Frame (ι → ℝ)) := ↥g.ordinary → ℝ

def split (g : Frame (ι → ℝ)) : g.Space →L[ℝ] Free g × Ordinary g :=
  (ContinuousLinearMap.pi fun i : ↥g.free =>
    ContinuousLinearMap.proj (⟨i.val,Finset.mem_union_left _ i.2⟩ : g.coords)).prod
  (ContinuousLinearMap.pi fun i : ↥g.ordinary =>
    ContinuousLinearMap.proj (⟨i.val,Finset.mem_union_right _ i.2⟩ : g.coords))

omit [Fintype ι] in
theorem split_bijective [l.NeBot] (h : g.Valid l) : Bijective (split g) := by
  have hi : Injective (split g) := by
    intro x y he
    funext i
    rcases Finset.mem_union.mp i.2 with h | h
    · exact congrFun (congrArg Prod.fst he) ⟨i.1,h⟩
    · exact congrFun (congrArg Prod.snd he) ⟨i.1,h⟩
  have hd : Module.finrank ℝ g.Space = Module.finrank ℝ (Free g × Ordinary g) := by
    simpa [Frame.Space,Free,Ordinary,Module.finrank_prod] using h.coords_card
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (split g).toLinearMap)).mp hi⟩

def separate [l.NeBot] (h : g.Valid l) : g.Space ≃L[ℝ] Free g × Ordinary g :=
  (LinearEquiv.ofBijective (split g).toLinearMap (split_bijective h)).toContinuousLinearEquiv

structure Flagged (a : ℕ → ι → ℝ) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  first : Frame (ι → ℝ)
  frame : Frame (ι → ℝ)
  initial : first.Initial
  reached : Frame.Reaches (map (a ∘ σ) atTop) first frame
  n : ℕ
  layout : Layout frame (map (a ∘ σ) atTop) n
  logged : first.scales ⊆ frame.dependent

theorem flagged_of_unbounded {i : ι} (h : ¬ BddAbove (range (fun j => |a j i|))) :
    Nonempty (Flagged a) := by
  obtain ⟨σ,f,g,hm,_,hi,_,hne,_,hr,hd,hs,hc,_⟩ := exists_saturated_chart a i h
  obtain ⟨n,⟨L⟩⟩ := hr.valid.layout hs hc (hne.mono hr.scales)
  exact ⟨⟨σ,hm,f,g,hi,hr,n,L,hd⟩⟩

namespace Flagged
variable (C : Flagged a)

def coords (v : ι → ℝ) := split C.frame (C.frame.chart v)

theorem nonempty : Nonempty ↥C.frame.free :=
  ⟨⟨C.layout.scale 0,Finset.mem_sdiff.mpr ⟨(C.layout.index 0).2,C.layout.zero_free⟩⟩⟩

theorem converges : ∃ b, Tendsto (fun i => (C.coords (a (C.σ i))).2) atTop (𝓝 b) := by
  have h (j : ↥C.frame.ordinary) := C.layout.valid.ordinary j.1 j.2
  choose b hb using h
  exact ⟨b,tendsto_pi_nhds.mpr fun j => (hb j).comp tendsto_map⟩

abbrev box : Box :=
  letI := C.nonempty
  let x := fun i => (C.coords (a (C.σ i))).1
  { X := Free C.frame, Y := Ordinary C.frame, free := map x atTop,
    x := x, y := fun i => (C.coords (a (C.σ i))).2, b := C.converges.choose,
    hx := tendsto_map, hy := C.converges.choose_spec }

theorem grows (j : ↥C.frame.free) : Tendsto (fun i => C.box.x i j) atTop atTop :=
  (C.layout.valid.grows_free j.2).comp tendsto_map

end Flagged
end Hilbert16.Elimination
