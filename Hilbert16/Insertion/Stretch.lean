module

public import Hilbert16.Insertion.RecoveryCost

@[expose] public section

/-! The inverse bound for a triangular weighted rescaling depends only on
the lower block, the width, and the horizontal derivative of the width. -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Insertion.Controls
open Elimination
variable {ι : Type*} {l : Filter ι} {L U : Floor l}
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {K : ι → X →L[ℝ] Y} {J : ι → X →L[ℝ] Z}

theorem transfer (h : Controls L K J) (hl : U.Visible L.r) : Controls U K J := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha.transfer hl,he⟩

theorem sub {H : ι → X →L[ℝ] Z} (h : Controls L K J) (k : Controls L K H) :
    Controls L K (fun i => J i - H i) :=
  (h.pair k).linear (ContinuousLinearMap.fst ℝ Z Z - ContinuousLinearMap.snd ℝ Z Z)

theorem scalar {a : ι → ℝ} (h : Controls L K J) (ha : L.Moderate a) :
    Controls L K (fun i => a i • J i) :=
  h.post (ha.scalar (Floor.moderate_const (ContinuousLinearMap.id ℝ Z)))

variable (p : X →L[ℝ] Y) (t : X →L[ℝ] ℝ) (q : Y × ℝ →L[ℝ] X)
  (A : ι → Y →L[ℝ] Z) (B : ι → Y →L[ℝ] ℝ) (r : ι → ℝ)

def triangular (i : ι) := ((A i).comp p).prod (r i • t + (B i).comp p)

theorem stretch (hq : ∀ x, q (p x,t x) = x)
    (ha : Controls L A (fun _ => ContinuousLinearMap.id ℝ Y)) (hb : L.Moderate B) (hr : L.Visible r) :
    Controls L (triangular p t A B r) (fun _ => ContinuousLinearMap.id ℝ X) := by
  let F := fun i => (A i).comp p
  let G := fun i => r i • t + (B i).comp p
  have hp : Controls L (triangular p t A B r) (fun _ => p) := ha.recover (fst F G)
  have ht : Controls L (triangular p t A B r) (fun _ => t) := by
    have he := (snd (L := L) F G).sub (hp.post hb)
    refine (he.scalar hr.inverse).congr .rfl ?_
    filter_upwards [hr.nonzero] with i hi
    change (r i)⁻¹ • (r i • t + (B i).comp p - (B i).comp p) = t
    rw [add_sub_cancel_right,inv_smul_smul₀ hi]
  exact hp.reconstruct ht q (Eventually.of_forall fun _ => hq)

end Hilbert16.Insertion.Controls
