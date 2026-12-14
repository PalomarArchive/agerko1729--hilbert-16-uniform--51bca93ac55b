module

public import Hilbert16.Insertion.First.Rank
public import Hilbert16.Insertion.Plan.RowSplit

@[expose] public section

/-! Power-bounded inversion is stable under sufficiently
accurate perturbations of the derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

variable {ι : Type*} {r : Filter ι} {L : Floor r} {A : ι → V →L[ℝ] E}

namespace Controls

theorem from_inverse {B : ι → E →L[ℝ] V} (hb : L.Moderate B)
    (hi : ∀ᶠ i in r, LeftInverse (B i) (A i)) :
    Controls L A (fun _ => ContinuousLinearMap.id ℝ V) :=
  ((refl A).post hb).congr .rfl (hi.mono fun _ h => ContinuousLinearMap.ext h)

theorem perturb (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V)) :
    ∃ k : ℕ, 0 < k ∧ ∀ (B : ι → V →L[ℝ] E) (c : ℝ),
      (∀ᶠ i in r, ∀ v, ‖A i v‖ ≤ ‖B i v‖ + c * L.r i ^ k * ‖v‖) →
        Controls L B (fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨n,hn⟩ := hM.coeff_one
  refine ⟨n+1,Nat.succ_pos _,fun B c he => ⟨_,(Floor.moderate_const 2).mul hM,?_⟩⟩
  have ht : Tendsto (fun i => |c| * L.r i) r (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul |c|
  filter_upwards [h,hn,he,L.pos,ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2))]
    with i hi hn he hp ht
  have hc : M i * (c * L.r i ^ (n+1)) ≤ 1/2 := by
    rw [Real.norm_of_nonneg hi.1] at hn
    calc
      _ ≤ M i * (|c| * L.r i ^ (n+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hi.1
      _ = (M i * L.r i ^ n) * (|c| * L.r i) := by rw [pow_succ]; ring
      _ ≤ _ := (mul_le_of_le_one_left (by positivity) hn).trans ht
  refine ⟨mul_nonneg zero_le_two hi.1,fun v => ?_⟩
  have h' := (hi.2 v).trans (mul_le_mul_of_nonneg_left (he v) hi.1)
  have h'' := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
  simp only [ContinuousLinearMap.id_apply] at h' ⊢
  linarith

end Controls

variable {K : GraphRules} {B X : Vertex K} {S : B.fields} {U : X.fields} {M : HitFloor}
    {v : View B S X M U} {s : v.Surface} {b : RowSplit s.E} {τ : ι → ℕ}

theorem View.Surface.Regular.control (h : s.Regular b) (ht : Tendsto τ r atTop) (hv : L.Visible (M.r ∘ τ)) :
    Controls L (s.exactMatrix b ∘ v.p ∘ X.box.atHit ∘ τ) (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨j,hj,hi⟩ := h
  exact Controls.from_inverse ((hj.pull ht).transfer hv) ((ht.eventually hi).mono fun _ h => h.1)

end Hilbert16.Insertion
