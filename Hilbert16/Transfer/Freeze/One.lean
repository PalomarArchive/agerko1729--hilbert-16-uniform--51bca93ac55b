module

public import Hilbert16.Transfer.One.Model
public import Hilbert16.Transfer.Freeze.Action
public import Hilbert16.Transfer.Freeze.Weight

@[expose] public section

/-! Uniform freezing of the one-rate model at intermediate levels. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α Y : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {L : Layout f l n} {M : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hl : L.child P.r ≤ i) (hi : i < P.r)

include hs hl hi

lemma freezing_action (k : ℕ) : L.FreezingOn M bg J i (P.action^k) := by
  let Q := L.depAction bg P.r P.c P.ρ P.a
  refine FreezingOn.of_halo (G := Q^k)
    (fun _ hw => congrArg (· ^ k) (hw.depAction P.dep hl P.support P.ρ P.a).symm) ?_
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,hD⟩ := h.halo_action e P.dep hl hi P.support (hs A hA).1 (hs A hA).2.1 P.background P.affine P.rate
  refine ⟨k*D,?_⟩
  filter_upwards [hD] with v hv
  refine ⟨hv.1.pow k,?_⟩
  rw [Pi.pow_apply,norm_pow,mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hv.2.2 k

include hJ

lemma freezing_smooth {v u : ℕ} (hu : u ≤ v) :
    L.FreezingOn M bg J i (One.smooth P.E (fun x => ‖x.1 P.r‖) P.action (P.columns Prod.snd) v u) := by
  let Q := L.depAction bg P.r P.c P.ρ P.a
  let W := fun k (x : Point n Y) => P.g v u k x.2 / Q x ^ k
  let E := P.E v
  have hD := div_nonneg E.base (half_pos P.rate).le
  refine FreezingOn.gated (W := W) (hs M le_rfl).1 P.dep hi hl (P.background P.r) E.pos hD E.small E.prefactor ?_ ?_
  · intro z hz
    have he : Q (lowerPoint i z) = P.action z := hz.depAction P.dep hl P.support P.ρ P.a
    unfold Gevrey.realize depRadius W
    rw [he,hz.depScale P.dep hl];rfl
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,hD⟩ := h.halo_action e P.dep hl hi P.support (hs A hA).1 (hs A hA).2.1 P.background P.affine P.rate
  filter_upwards [hD,h.band.halo_open i e hJ h.subset] with x hx hy k
  have hp : 0 < ‖T.Z P.r x.1‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hq : Q x.2 ≠ 0 := norm_pos_iff.mp ((mul_pos (half_pos P.rate) hp).trans_le hx.2.1)
  exact ⟨((P.analytic v u hu k _ hy).comp_of_eq analyticAt_snd rfl).div (hx.1.pow _) (pow_ne_zero _ hq),
    Gevrey.major_div (half_pos P.rate) hp (P.bound v u hu k _ hy) hx.2.1⟩

theorem freezing_row (v : ℕ) : L.FreezingOn M bg J i (P.row i v) := by
  unfold row One.child One.row
  refine FreezingOn.mul (FreezingOn.partial_weight (hs M le_rfl).1 (fun _ h _ => Finset.mem_Iic.mp h) P.affine _) ?_
  exact FreezingOn.sum _ fun k hk => (P.freezing_action hs hl hi k).mul
    (P.freezing_smooth hJ hs hl hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

end Hilbert16.Flags.Layout.Model
