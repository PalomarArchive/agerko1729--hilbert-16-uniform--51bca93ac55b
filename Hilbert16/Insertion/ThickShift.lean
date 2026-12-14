module

public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! Late shrinking balls around any sequence already in the
drift filter remain in the same filter. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.System
open Elimination Box Flags Reexpansion
variable {α : Type} (D : System α) {ι : Type*} {l : Filter ι} {c : Y D.f}
  {x y : ι → Space D.f} {L : Floor l} {M : ℝ}

theorem ball_shift (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c)) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (over l (fun i => closedBall (x i) (r i))) (D.box.drift ×ˢ 𝓝 c) := by
  let s := fun i => closedBall (x i) (r i)
  let d := fun q : ι × Space D.f => q.2 - x q.1
  have ht : Tendsto d (over l s) (𝓝 0) := squeeze_zero_norm' (over_iff.mpr
    (Eventually.of_forall fun i z hz => by change ‖z-x i‖ ≤ _; rw [← dist_eq_norm]; exact hz)) (hr.comp (base l s))
  have hu := hx.comp (base l s)
  have hf := D.box.drift_add.comp ((tendsto_fst.comp hu).prodMk ht.fst_nhds)
  have hs := (tendsto_snd.comp hu).add ht.snd_nhds
  rw [Prod.snd_zero,add_zero] at hs
  exact (hf.prodMk hs).congr' (Eventually.of_forall fun z => add_sub_cancel (x z.1) z.2)

theorem shift_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space D.f → E}
    (hf : BoundedSlope (D.box.drift ×ˢ 𝓝 c) f) (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) :
    ∃ b : ℝ, ∀ᶠ i in l, ‖f (y i)-f (x i)‖ ≤ b * L.r i := by
  obtain ⟨C,hC,hg⟩ := hf.bound
  have ht := D.ball_shift hx (show Tendsto (fun i => M * L.r i) l (𝓝 0) by simpa only [mul_zero] using L.zero.const_mul M)
  refine ⟨C*M,?_⟩
  filter_upwards [hd,over_iff.mp (ht.eventually (hf.diff.and hg))] with i hi hg
  have hh : y i ∈ closedBall (x i) (M * L.r i) := by rwa [mem_closedBall,dist_eq_norm]
  have he := (convex_closedBall (x i) _).norm_image_sub_le_of_norm_fderiv_le (fun _ h => (hg _ h).1)
    (fun _ h => (hg _ h).2) (mem_closedBall_self ((norm_nonneg _).trans hi)) hh
  exact he.trans ((mul_le_mul_of_nonneg_left hi hC).trans_eq (mul_assoc _ _ _).symm)
end Hilbert16.Insertion.System
