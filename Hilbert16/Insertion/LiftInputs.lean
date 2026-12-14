module

public import Hilbert16.Insertion.MoveInputs
public import Hilbert16.Insertion.WorkspaceActive

@[expose] public section

/-! The original free projection is prescribed exactly. The lifted
free tuple remains in the drift filter under a vanishing change. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable (W : Workspace C.lower D) {c : W.slots.V × W.P} {ι : Type*} {l : Filter ι}
  {x y : ι → W.Inputs} {σ : ι → ℕ} (hσ : Tendsto σ l atTop) (hx : Tendsto x l (W.ranges c))
  (he : ∀ᶠ i in l, W.original (y i) = A.rest.atHit (σ i))
  (hd : Tendsto (fun i => y i - x i) l (𝓝 0))
include hσ hx he hd

theorem moves_to : Tendsto y l (W.ranges c) := by
  have hu := D.box.drift_add.comp (((tendsto_fst.comp hx).mono_right inf_le_left).prodMk hd.fst_nhds)
  have hv := (tendsto_snd.comp hx).add hd.snd_nhds
  rw [Prod.snd_zero,add_zero] at hv
  have ht : Tendsto (Prod.fst ∘ y) l (comap W.project A.rest.free) :=
    tendsto_comap_iff.mpr ((A.rest.hx.comp hσ).congr' (he.mono fun _ h => congrArg Prod.fst h.symm))
  exact (tendsto_inf.mpr ⟨hu.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).1 (y i).1),ht⟩).prodMk
    (hv.congr' (Eventually.of_forall fun i => add_sub_cancel (x i).2 (y i).2))

theorem raise_to (he' : ∀ᶠ i in l, (C.upper W).original (C.raise W (y i,A.z (σ i))) = X.box.atHit (σ i)) :
    Tendsto (fun i => C.raise W (y i,A.z (σ i))) l ((C.upper W).ranges c) := by
  have hy := C.moves_to W hσ hx he hd
  have hu := tendsto_fst.comp hy
  rw [← C.upper_free W] at hu
  have ht : Tendsto (fun i => A.read ((y i).2.1,A.z (σ i))) l (𝓝 X.box.b) :=
    (X.box.hy.comp hσ).congr' (he'.mono fun _ h => congrArg Prod.snd h.symm)
  exact hu.prodMk (ht.prodMk_nhds (tendsto_snd.comp hy).snd_nhds)

end Hilbert16.Insertion.Vertex.Centre
